// Exhaust endpoint identifications on a finite quotient of the vertex flags.
// The Python driver supplies exact orbit, fan and solid-boundary tables.
#ifdef NDEBUG
#error This certificate requires assertions to be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Ints = std::vector<int>;
using Triple = std::array<int, 3>;

struct Option {
    int first = -1, second = -1;
    std::vector<std::pair<int, int>> images;
};

struct Branch {
    Triple options{};
    int length = 0;
};

struct Solid {
    Ints types;
    std::vector<Triple> moves;
};

class Search {
    int n, blocks, count;
    Ints block, s1, s2, s3, order, types;
    Ints chosen, forward, backward;
    std::vector<Option> options;
    std::vector<Ints> by_block, lookup, larger;
    std::vector<Solid> solids;
    std::vector<std::pair<int,int>> anchor;
    std::vector<Ints> frames, edge_queries, option_action, block_action;
    int local_order;
    bool emit;
    std::uint64_t nodes = 0, solutions = 0, certified = 0, essential = 0, canonical = 0;

    static Ints read(int length) {
        Ints v(length);
        for (int &x : v) std::cin >> x;
        return v;
    }

    bool available(int i) const {
        const Option &o = options[i];
        return chosen[o.first] < 0 && chosen[o.second] < 0;
    }

    void set_option(int i, bool insert) {
        const Option &o = options[i];
        assert(insert ? available(i) : chosen[o.first] == i && chosen[o.second] == i);
        chosen[o.first] = chosen[o.second] = insert ? i : -1;
        for (auto [x,y] : o.images) {
            forward[x] = insert ? s1[y] : -1;
            backward[s1[y]] = insert ? x : -1;
        }
    }

    // Complete a known polygon segment. Once 'limit' possibilities exist
    // this segment cannot improve the current exhaustive branching choice.
    void paths(int a, int b, int steps, Branch path,
               std::vector<Branch> &answers, std::size_t limit) {
        if (steps == 0) {
            if (a == b) answers.push_back(path);
            return;
        }
        if (forward[a] >= 0) {
            paths(forward[a], b, steps-1, path, answers, limit);
            return;
        }
        auto extend = [&](int i) {
            if (i < 0 || !available(i)) return;
            set_option(i, true);
            path.options[path.length++] = i;
            paths(forward[a], b, steps-1, path, answers, limit);
            --path.length;
            set_option(i, false);
        };
        if (steps == 1) {
            extend(lookup[a][b]);
            return;
        }
        for (int i : by_block[block[a]]) {
            extend(i);
            if (answers.size() >= limit) return;
        }
    }

    bool solid_boundaries(const Ints &s0) const {
        // Map every flag of an actual model solid to the proposed quotient.
        // A second path to a model flag must give the same quotient flag.
        std::vector<bool> covered(n, false);
        for (int x = 0; x < n; ++x) {
            if (covered[x]) continue;
            auto [model, root] = anchor[types[x]];
            const Solid &solid = solids[model];
            Ints image(solid.types.size(), -1), queue{root};
            image[root] = x;
            for (std::size_t j = 0; j < queue.size(); ++j) {
                int f = queue[j], y = image[f];
                if (solid.types[f] != types[y]) return false;
                covered[y] = true;
                Triple adjacent{s0[y], s1[y], s2[y]};
                for (int i = 0; i < 3; ++i) {
                    int g = solid.moves[f][i], z = adjacent[i];
                    if (image[g] < 0) {
                        image[g] = z;
                        queue.push_back(g);
                    } else if (image[g] != z) return false;
                }
            }
            assert(queue.size() == solid.types.size());
        }
        return true;
    }

    static bool descends(const Ints &s0, const Ints &projection) {
        Ints image(s0.size(), -1);
        for (std::size_t x = 0; x < s0.size(); ++x) {
            int a = projection[x], b = projection[s0[x]];
            if (image[a] >= 0 && image[a] != b) return false;
            image[a] = b;
        }
        return true;
    }

    // Independently continue every possible root rotation across all edges.
    // A surviving rotation must keep surviving at every neighboring frame.
    int geometric_stabilizer(const Ints &s0) const {
        unsigned int alive = (1U << edge_queries.size()) - 1;
        while (true) {
            unsigned int next = alive;
            for (std::size_t k = 0; k < edge_queries.size(); ++k) {
                if (!(alive & (1U << k))) continue;
                const Ints &queries = edge_queries[k];
                for (std::size_t j = 0; j < queries.size(); j += 2) {
                    int t = frames[s0[queries[j]]][s0[queries[j+1]]];
                    if (t < 0 || !(alive & (1U << t))) {
                        next &= ~(1U << k);
                        break;
                    }
                }
            }
            if (next == alive) {
                int size = 0;
                for (unsigned int bits = alive; bits; bits >>= 1) size += bits & 1U;
                return size;
            }
            alive = next;
        }
    }

    bool canonical_frame() const {
        for (std::size_t k = 0; k < option_action.size(); ++k) {
            for (int b = 0; b < blocks; ++b) {
                int image = option_action[k][chosen[block_action[k][b]]];
                if (image < chosen[b]) return false;
                if (image > chosen[b]) break;
            }
        }
        return true;
    }

    void record() {
        ++solutions;
        Ints s0(n);
        for (int x = 0; x < n; ++x) s0[x] = s1[forward[x]];
        for (int x = 0; x < n; ++x) {
            assert(s0[s0[x]] == x && s0[s2[x]] == s2[s0[x]] && s0[s3[x]] == s3[s0[x]]);
            int y = x;
            for (int j = 0; j < order[x]; ++j) y = forward[y];
            assert(x == y);
        }
        if (!solid_boundaries(s0)) return;
        ++certified;
        int stabilizer = local_order;
        for (const Ints &projection : larger) {
            if (descends(s0, projection)) {
                int classes = 1 + *std::max_element(projection.begin(), projection.end());
                stabilizer = std::max(stabilizer, 336/classes);
            }
        }
        assert(geometric_stabilizer(s0) == stabilizer);
        if (stabilizer != local_order) return;
        ++essential;
        if (!canonical_frame()) return;
        ++canonical;
        if (emit || canonical == 1) {
            std::cout << "witness";
            for (int x : chosen) std::cout << ' ' << x;
            std::cout << '\n';
        }
    }

    void dfs() {
        ++nodes;
        std::vector<Branch> best;
        for (int u = 0; u < blocks; ++u) {
            if (chosen[u] >= 0) continue;
            std::vector<Branch> candidates;
            for (int i : by_block[u])
                if (available(i)) candidates.push_back({{i,0,0}, 1});
            if (candidates.empty()) return;
            if (best.empty() || candidates.size() < best.size()) best = std::move(candidates);
        }
        for (int x = 0; x < n; ++x) {
            if (x > s3[x]) continue; // changing the solid commutes with polygon traversal
            int a = x, b = x, remaining = order[x];
            while (remaining && forward[a] >= 0) { a = forward[a]; --remaining; }
            while (remaining && backward[b] >= 0) { b = backward[b]; --remaining; }
            if (!remaining) {
                if (a != b) return;
                continue;
            }
            if (remaining > 3) continue; // longer unfilled paths are checked later
            std::vector<Branch> candidates;
            paths(a, b, remaining, {}, candidates, best.size());
            if (candidates.empty()) return;
            if (candidates.size() < best.size()) best = std::move(candidates);
        }
        if (best.empty()) {
            record();
            return;
        }
        for (const Branch &branch : best) {
            for (int j = 0; j < branch.length; ++j) set_option(branch.options[j], true);
            dfs();
            for (int j = branch.length-1; j >= 0; --j) set_option(branch.options[j], false);
        }
    }

public:
    explicit Search(bool emit_all) : emit(emit_all) {
        std::cin >> n >> blocks >> count;
        assert(0 < n && n <= 336 && 0 < blocks && blocks <= 30);
        block = read(n); s1 = read(n); s2 = read(n); s3 = read(n);
        order = read(n); types = read(n);
        chosen.assign(blocks,-1); forward.assign(n,-1); backward.assign(n,-1);
        by_block.resize(blocks); lookup.assign(n, Ints(n,-1));
        for (int i = 0; i < count; ++i) {
            int length; std::cin >> length;
            Option o;
            for (int k = 0; k < length; ++k) {
                int x,y; std::cin >> x >> y;
                o.images.emplace_back(x,y);
                int b = block[x];
                if (o.first < 0) o.first = b;
                else if (b != o.first) {
                    assert(o.second < 0 || o.second == b);
                    o.second = b;
                }
                assert(lookup[x][s1[y]] < 0);
                lookup[x][s1[y]] = i;
            }
            if (o.second < 0) o.second = o.first;
            by_block[o.first].push_back(i);
            if (o.second != o.first) by_block[o.second].push_back(i);
            options.push_back(std::move(o));
        }
        int supergroups; std::cin >> supergroups;
        while (supergroups--) larger.push_back(read(n));
        anchor.resize(7, {-1,-1});
        for (int m = 0; m < 3; ++m) {
            int size; std::cin >> size;
            Solid solid;
            for (int j = 0; j < size; ++j) {
                int type, a, b, c; std::cin >> type >> a >> b >> c;
                solid.types.push_back(type);
                solid.moves.push_back({a,b,c});
                anchor[type] = {m,j};
            }
            solids.push_back(std::move(solid));
        }
        for (auto [m,j] : anchor) assert(m >= 0 && j >= 0);
        std::cin >> local_order;
        for (int i = 0; i < n; ++i) frames.push_back(read(n));
        int frame_count; std::cin >> frame_count;
        assert(frame_count <= 6 && n * local_order == 336);
        for (int i = 0; i < frame_count; ++i) edge_queries.push_back(read(60));
        int actions; std::cin >> actions;
        for (int i = 0; i < actions; ++i) {
            block_action.push_back(read(blocks));
            option_action.push_back(read(count));
        }
        assert(std::cin);
    }

    void run() {
        dfs();
        assert(essential == canonical*option_action.size());
        std::cout << "counts " << nodes << ' ' << solutions << ' '
                  << certified << ' ' << essential << ' ' << canonical << '\n';
    }
};

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && std::string(argv[1]) == "--emit"));
    Search(argc == 2).run();
}
