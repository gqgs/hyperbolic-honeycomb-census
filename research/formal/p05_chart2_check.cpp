// Reroot the independent polygon-walk verifier at specified original options.
#define main p05_whole_tree_main
#include "p05_upper_check.cpp"
#undef main

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    try {
        Verifier checker;
        checker.read();
        checker.staticConflicts();
        State state;
        state.forbidden = checker.singles;
        for (int j = 2; j < argc; ++j) {
            size_t used;
            int option = stoi(argv[j], &used);
            checker.require(used == string(argv[j]).size() && 0 <= option && option < O,
                            "invalid root option");
            checker.require(checker.close(state, option, checker.pairConflict),
                            "inconsistent root assumptions");
        }
        ifstream packet(argv[1], ios::binary);
        checker.require(bool(packet), "packet is unreadable");
        checker.tree.assign(istreambuf_iterator<char>(packet), istreambuf_iterator<char>());
        auto count = checker.verify(state, 0);
        checker.require(checker.pos == checker.tree.size(), "trailing records");
        cout << count << ' ' << checker.node << ' ' << checker.leaf << '\n';
        return 0;
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
