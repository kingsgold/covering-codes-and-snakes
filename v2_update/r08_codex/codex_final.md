**突破：K₅(9,4) ≤ 247**，较 r07 的 249 减少 2 词。

- 找到[递归构造](r08_codex/records/covering-code-5-9-4-upper-247.yml)和 [SAT 构造](r08_codex/records/sat/covering-code-5-9-4-upper-247.yml)，两者不等价。
- 三路验证全部覆盖 1,953,125 个词，5 项破坏性负对照全部通过。
- 证明固定 240 词前缀时至少需要 7 个补点，Lean 条件定理通过。
- `partial2`、`quaternary1` 均已完成。

[独立冷审](r08_codex/lead_audit/audit_r08_codex.json) **`all_passed=true`** · [STATUS](r08_codex/STATUS.md) · [实验记录](r08_codex/experiments.md)

仅对比冻结基线，未核验实时世界纪录。未外投、未使用云端算力，计算任务已全部退出。