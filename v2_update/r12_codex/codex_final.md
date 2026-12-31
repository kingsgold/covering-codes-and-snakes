**突破成功，K₅(10,5) ≤ 155**，比 r10 减少 3 词。

- 全部 9,765,625 个词验证通过，覆盖半径恰为 5。
- 两套独立 C++ 复验通过，破坏性负对照全部被拒。
- Lean 4.36.0 纯 Init 核验补点及合并定理，内核重放通过。
- 独立冷审 `all_passed=true`，搜索逐字节复现。

[155 词证书](r12_codex/records/covering-code-5-10-5-upper-155.yml) · [冷审回执](r12_codex/lead_audit/audit_r12_codex.json) · [STATUS.md](r12_codex/STATUS.md)

全程本地 CPU，零云端任务，未外投。仅比较项目冻结基线，未证明全局最优。