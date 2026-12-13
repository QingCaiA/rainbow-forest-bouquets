# 定理与 Lean 对照

主命名空间为 Rainbow.Crown。完整检查输入见 [Audit.lean](Audit.lean)，输出见 [verification/check.txt](verification/check.txt)。查阅声明时可搜索表中名字。所有阶均以固定目标图为前提。

| 数学对象或步骤 | 定义、主声明与文件 |
|---|---|
| 原题的非诱导副本、逐色全称量词、实际最小元 | [Graph.Copy 和 Graph.Universal](Rainbow/Graph.lean)，[Top 与 LowerScale](Rainbow/Ceiling.lean#L14)。每个宿主无向边在 mass 中算两次。[Matches](Rainbow/Simultaneous.lean) 要求对称和恰好两倍的配额。IsLeast 底层集合包含所有合格起点 |
| 目标图结构 | [ForestOver 与 Cyclic](Rainbow/EmbedDefs.lean)，[Bouquets](Rainbow/Bouquet.lean)，[Orchards](Rainbow/Layout.lean#L32)，[Family](Rainbow/Boundary.lean#L13)。一个无向边选一个方向记在有限集内，Graph.Covers 要求双向恢复输入图。外接树前必须有环 |
| 论文定理 1 的主等价式 | [classification](Rainbow/Boundary.lean#L66) 同时给任意正常数的 Top、带明确上界和整数分母的 Sharp、以及负向 LowerScale 的充要条件。[degree_two](Rainbow/DegreeTwo.lean#L141) 验证所有非空子集有低度点及某个非空子集最小度至少二 |
| 任意图上的必要性 | [Test](Rainbow/Criterion.lean#L11)，[OpenAt](Rainbow/Owners.lean#L9)，[necessary_realization](Rainbow/Ceiling.lean#L22)，[reject、small、exclusive、necessary](Rainbow/Ceiling.lean#L48)。small 对每个实数 $M\ge0$ 给严格比较。rate 的原幂表达见 [formula](Rainbow/Scale.lean) |
| 前置强迫量 | [root_choice](Rainbow/Alternative.lean#L20) 改写已有根选择。[no_roots](Rainbow/Roots.lean)、[peel](Rainbow/Peel.lean)、[eventual_strong](Rainbow/Budget.lean)、[cyclic_upper](Rainbow/Threshold.lean) 均为旧输入 |
| 引理 4 | [rectangle 与 fee](Rainbow/Opposite.lean)，[blocked、opposite 和 compare](Rainbow/Balance.lean)。允许两个根相同、两集合相交，使用小色边上限和全色边上限 |
| 引理 5 | [sink](Rainbow/Tournament.lean#L16)，[remaining、Tiers 与 tiers](Rainbow/Tiers.lean)。按 $i\le j$ 和剩余深度提供全称禁集保证 |
| 实现证书 | [Tiny、Layout、UniqueEdge](Rainbow/Layout.lean#L15)，[preserve 与 choose_point](Rainbow/JoinPoint.lean)，[place_part、place](Rainbow/Place.lean)。无可用根数量结论时不单独从 Ordered 推出阈值 |
| 引理 6 | [depth](Rainbow/Layout.lean#L48)，[coding 与 base](Rainbow/Owners.lean#L21)，[strip 与 peel_ring](Rainbow/Strip.lean#L39)，[attach](Rainbow/Attach.lean#L11)，[record 和 compile_test](Rainbow/Criterion.lean#L16)。从最终消环集得到外接树以前的可用标号 |
| 直方图与两种宿主情形 | [dispersed、finite、joint](Rainbow/ForcingTree.lean)。先定 $m,h$，再取分母，充分大 $k$ 先定配额，再对所有实现与有界目标量化。[positive 和 accept](Rainbow/Boundary.lean#L24) 转到最小起点 |
| 定理 2 | [Quiet、Apart、union_rule 和 union_order](Rainbow/Separated.lean)。[repeat_screen 和 repeated](Rainbow/Copies.lean) 处理任意至少两个分量标号。前者仅为旧检验的传递，后者给新检验的充要式 |
| 定理 3 | [Eight.build、pass、needs_edge、counterexample、separation](Rainbow/Eight.lean#L57)。[repeat_degree](Rainbow/ProductDegree.lean#L41) 对任何非空有限复制集保持退化度二，应用于 counterexample 中的单份证明。separation 比较两个实际最小起点 |
| 继承的单色块与旧开打包条件 | [plan](Rainbow/PacketPlan.lean)，[twins_realize](Rainbow/ModuleColor.lean)，[Screen 和 Tri.hit](Rainbow/Block.lean)。这里的 Test 比 Screen 多了同一集合内全局至多一条边 |

## 形式化范围

* 负向等价式在 Family 假设内成立，负向上界无此假设。没有声明所有通过 Test 的退化度二图都达到最高阶。
* 对不连通的两个部分，union_rule 只要求 Apart。union_order 还要求并图有 Family 的构造。repeated 是集合检验的定理。八点反例的重复图直接用通用负向结论，未假设某个并图下界。
* 旧文献中的其他指数供边界比较。本文没有重新证明那些论文的全部结果。脚本、示意图、检索结果均不作为 Lean 的判定器。
