// Compare rooted geometric residue templates to the literal archived flag states.
// A candidate is replayed on every row and every edge. A spanning-tree or
// colour-refinement check alone cannot establish consistency around a loop.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Row = std::array<int,4>;
using Template = std::vector<Row>;
using Ranks = std::array<int,3>;

static bool match(const Template& t, const std::vector<Row>& state,
                  const std::vector<int>& tags, const Ranks& ranks,
                  int start, std::vector<int>& image) {
    image.assign(t.size(), -1);
    image[0] = start;
    for (std::size_t i = 0; i < t.size(); ++i) {
        int q = image[i];
        if (q < 0 || tags.at(q) != t[i][0]) return false;
        for (int a = 0; a < 3; ++a) {
            int n = state[q][ranks[a]];
            int& target = image.at(t[i][1+a]);
            if (target < 0) target = n;
            else if (target != n) return false;
        }
    }
    return true;
}

static void control() {
    // All observations agree and the smaller graph is locally reversible.
    // The larger target fails the source self-loop at rank zero.
    Template single = {{0,0,0,0}};
    std::vector<Row> states = {{1,0,0,0},{0,1,1,1}};
    std::vector<int> image;
    if (match(single, states, {0,0}, {0,1,2}, 0, image))
        throw std::runtime_error("a false loop was accepted");
    if (!match(single, states, {0,0}, {1,2,3}, 0, image))
        throw std::runtime_error("a true loop was rejected");
}

int main() {
    control();
    std::array<std::vector<Template>,4> templates;
    for (auto& list : templates) {
        int count; std::cin >> count;
        for (int j = 0; j < count; ++j) {
            int size; std::cin >> size;
            Template t(size);
            for (auto& row : t) for (int& x : row) std::cin >> x;
            list.push_back(std::move(t));
        }
    }
    int family, subgroup, n, records, total = 0;
    std::array<long long,4> components{}, transitions{};
    std::vector<int> image;
    while (std::cin >> family >> subgroup >> n >> records) {
        std::vector<int> tags(n);
        std::vector<Row> states(n);
        for (int& t : tags) std::cin >> t;
        for (int r = 1; r < 4; ++r) for (auto& s : states) std::cin >> s[r];
        for (int rec = 0; rec < records; ++rec) {
            for (auto& s : states) std::cin >> s[0];
            if (!std::cin) throw std::runtime_error("incomplete record");
            ++total;
            for (int k = 0; k < 4; ++k) {
                Ranks rs; int i = 0;
                for (int r = 0; r < 4; ++r) if (r != k) rs[i++] = r;
                std::vector<bool> seen(n, false);
                for (int q = 0; q < n; ++q) {
                    if (seen[q]) continue;
                    bool found = false;
                    for (const auto& t : templates[k]) {
                        if (t[0][0] != tags[q] || !match(t, states, tags, rs, q, image)) continue;
                        for (int s : image) seen.at(s) = true;
                        ++components[k];
                        transitions[k] += 3 * t.size();
                        found = true;
                        break;
                    }
                    if (!found) {
                        std::cerr << "unmatched family/subgroup/record/rank/state " << family << ' '
                                  << subgroup << ' ' << rec << ' ' << k << ' ' << q << '\n';
                        return 2;
                    }
                }
            }
        }
    }
    std::cout << "Archive records " << total << "\nComponent maps";
    for (auto x : components) std::cout << ' ' << x;
    std::cout << "\nVerified directed rank edges";
    for (auto x : transitions) std::cout << ' ' << x;
    std::cout << '\n';
    return total == 10242 ? 0 : 3;
}
