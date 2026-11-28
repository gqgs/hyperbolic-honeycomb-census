// Compare realized flag systems by all rooted colored flag walks.
// Input models use little-endian uint16 endpoint indices. Equality uses
// complete minimized tables; digests are generated only for file checks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::array<int, 4>;
using Key = std::array<int, 5>;
using Code = std::vector<std::uint16_t>;
using Vec = std::vector<int>;
void check(bool yes, const char *message) {
  if (!yes)
    throw std::runtime_error(message);
}

struct Machine {
  std::vector<Row> move;
  Vec tag, local, site_sign;
  int local_count = 0;

  // Ordered signatures are ranked without incorporating the number of
  // original states represented by a signature. Covers can then agree.
  int refine(Vec &color, int first) const {
    int n = static_cast<int>(color.size());
    std::vector<Key> k(n);
    Vec indices(n), next(n);
    std::iota(indices.begin(), indices.end(), 0);
    int old = 1 + *std::max_element(color.begin(), color.end());
    while (true) {
      for (int i = 0; i < n; ++i) {
        k[i][0] = color[i];
        for (int j = 0; j < 4; ++j)
          k[i][j + 1] = j < first ? 0 : color[move[i][j]];
      }
      std::sort(indices.begin(), indices.end(),
                [&](int a, int b) { return k[a] < k[b]; });
      int count = 0, previous = -1;
      for (int i : indices) {
        if (previous < 0 || k[i] != k[previous])
          ++count;
        next[i] = count - 1;
        previous = i;
      }
      color.swap(next);
      if (count == old)
        return count;
      old = count;
    }
  }

  void initialize() {
    local = tag;
    local_count = refine(local, 1);
  }

  Code canonical() const {
    Vec color = local;
    int count = refine(color, 0);
    Code result(5 * count);
    for (std::size_t i = 0; i < move.size(); ++i) {
      std::size_t j = 5 * color[i];
      result[j] = tag[i];
      for (int op = 0; op < 4; ++op)
        result[j + 1 + op] = color[move[i][op]];
    }
    return result;
  }
};

bool chiral(const Code &code) {
  int n = code.size() / 5;
  Vec sign(n, -1), todo{0};
  sign[0] = 0;
  for (std::size_t i = 0; i < todo.size(); ++i) {
    int x = todo[i];
    for (int j = 1; j <= 4; ++j) {
      int y = code[5 * x + j];
      if (sign[x] == sign[y])
        return false;
      if (sign[y] < 0) {
        sign[y] = 1 - sign[x];
        todo.push_back(y);
      }
    }
  }
  check(static_cast<int>(todo.size()) == n, "disconnected minimal flag graph");
  return true;
}

void check_orientation(const Machine &m, const Code &code) {
  // Site-to-neighbor transports are an edge bisector reflection times a
  // frame change. The frame determinant is the product of the two ordered
  // corner signs. Zero records a reversing element in the marked stabilizer.
  bool marked_preserves = true;
  for (std::size_t i = 0; i < m.move.size(); ++i) {
    int j = m.move[i][0];
    if (m.site_sign[i] * m.site_sign[j] != -1)
      marked_preserves = false;
  }
  bool geometric = chiral(code);
  check(!geometric || marked_preserves, "marked reversing isometry missed");
  if (code.size() == 5 * m.move.size())
    check(geometric == marked_preserves,
          "physical and flag-parity chirality disagree");
}

bool model(std::ifstream &in, Machine &m) {
  if (in.peek() == std::char_traits<char>::eof())
    return false;
  for (auto &r : m.move) {
    int lo = in.get(), hi = in.get();
    check(lo >= 0 && hi >= 0, "truncated endpoint record");
    r[0] = lo + 256 * hi;
    check(r[0] < static_cast<int>(m.move.size()), "endpoint out of range");
  }
  for (std::size_t i = 0; i < m.move.size(); ++i)
    for (int op = 0; op < 4; ++op)
      check(m.move[m.move[i][op]][op] == static_cast<int>(i),
            "noninvolutive flag change");
  return true;
}

void negative_controls(const Machine &m, const Code &expected) {
  // Reverse the numbering. Also deliberately double the presentation by a
  // parity sheet toggling at every step. Both describe the same full table.
  Machine doubled;
  int n = m.move.size();
  for (int i = 0; i < 2 * n; ++i) {
    int a = n - 1 - (i % n);
    Row r{};
    for (int j = 0; j < 4; ++j)
      r[j] = (1 - i / n) * n + n - 1 - m.move[a][j];
    doubled.tag.push_back(m.tag[a]);
    doubled.move.push_back(r);
  }
  doubled.initialize();
  check(doubled.canonical() == expected,
        "label/sheet gauge changed isometry type");
}

void u16(std::ostream &out, std::uint16_t v) {
  out.put(static_cast<char>(v & 255));
  out.put(static_cast<char>(v >> 8));
}

int main(int argc, char **argv) {
  check(argc == 2, "supply output path for canonical tables");
  int subgroups;
  std::cin >> subgroups;
  std::map<Code, int> types;
  std::set<Code> reference;
  int raw = 0, refs = 0;
  for (int i = 0; i < subgroups; ++i) {
    int n;
    std::string sat_file, ref_file;
    std::cin >> n >> std::quoted(sat_file) >> std::quoted(ref_file);
    Machine m;
    m.move.resize(n);
    m.tag.resize(n);
    m.site_sign.resize(n);
    for (int x = 0; x < n; ++x)
      std::cin >> m.tag[x] >> m.move[x][1] >> m.move[x][2] >> m.move[x][3] >>
          m.site_sign[x];
    check(static_cast<bool>(std::cin), "invalid local flag input");
    m.initialize();
    std::ifstream sat(sat_file, std::ios::binary);
    check(sat.good(), "no SAT model file");
    int count = 0;
    while (model(sat, m)) {
      Code code = m.canonical();
      check_orientation(m, code);
      if (count == 0)
        negative_controls(m, code);
      ++types[code];
      ++count;
    }
    raw += count;
    if (ref_file != "-") {
      std::ifstream ref(ref_file, std::ios::binary);
      check(ref.good(), "no reference file");
      while (model(ref, m)) {
        Code code = m.canonical();
        check_orientation(m, code);
        check(reference.insert(code).second, "duplicate prior isometry class");
        ++refs;
      }
    }
    std::cout << "marked " << i << " " << count << " local metric states "
              << m.local_count << std::endl;
  }
  std::map<int, int> orders, bipartite, multiplicities;
  std::ofstream out(argv[1], std::ios::binary);
  check(out.good(), "cannot write canonical tables");
  for (auto &[code, k] : types) {
    int n = code.size() / 5;
    check(336 % n == 0, "nonintegral root stabilizer");
    ++orders[336 / n];
    if (chiral(code))
      ++bipartite[336 / n];
    ++multiplicities[k];
    if (refs)
      check(reference.count(code), "SAT class absent from reference");
    u16(out, n);
    for (auto x : code)
      u16(out, x);
  }
  if (refs)
    check(types.size() == reference.size(), "reference class absent from SAT");
  std::cout << "raw " << raw << " independent classes " << types.size()
            << " compared " << refs << "\n";
  for (auto [k, v] : orders)
    std::cout << "order " << k << " classes " << v << " chiral " << bipartite[k]
              << "\n";
  std::cout << "presentation multiplicities";
  for (auto [k, v] : multiplicities)
    std::cout << " " << k << ":" << v;
  std::cout << std::endl;
}
