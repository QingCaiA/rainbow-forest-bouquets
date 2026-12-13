# 查新记录与研究边界

核对时间为北京时间 2026 年 12 月 13 日。先定位公开问题、量词、最接近的强迫与构造，再按证明中的新步骤、并图现象和可计算检验复查。下文的“新增”只指相对所列公开版本的差异。

## 一、公开问题

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019 年 3 月 11 日提交 Gallai 染色的分布问题。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019 年 10 月 30 日提交改进。[Yan 单作者稿](https://arxiv.org/abs/2303.10748)于 2023 年 3 月 19 日提交，9 月 12 日撤回，未用作有效证明。
* [Jun Yan 在 Warwick 的报告，第 4、31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)封面署 2023 年 5 月 19 日。报告从连通图开始，末页明确问所有退化度二图的阶。讲义署期不确定最早上线时间。
* [Zhuo Wu、Jun Yan](https://arxiv.org/abs/2309.05606) 的预印本首版于 2023 年 9 月 11 日 16:41 UTC 提交。[原文第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2)定义 1.3 和问题 1.5 对一般图提问，含非连通图。固定 $H,k$，取最小起点，从该点起全称量化所有宿主顶点数，再全称量化所有总和正确、有标号、允许为零的配额，最后存在一个精确回避染色。彩虹要求跨分量的所有目标边互异。原文定理 1.2 解决三角形阶，定理 1.7–1.9 讨论森林与各退化度。本文选取母题下的最高阶子问题。未发现原作者单列过本次的森林挂环判据或八点图并图问题。
* [Cao、Lu、Zhang](https://arxiv.org/abs/2608.04845) 的随机图工作于 2026 年 8 月 5 日提交，8 月 20 日修订。其计数及熵转移与完全图上对每个指定直方图给一个实现有不同量词。

## 二、逐项比较

以下同账号版本均以公开的固定提交为依据。早期伪森林、风车、退化度分离和九点分类在北京时间 2026 年 12 月 12 日完成，其余表中专题在 12 月 13 日完成。代码复用范围见 [NOTICE](NOTICE.md)。

| 论文结果 | 最接近的原始版本 | 旧方法能做到的部分及本次增量 |
|---|---|---|
| §2 任意图的必要性 | [七点链 c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) 和 [环链 ca5cbb7 的 Block](https://github.com/QingCaiA/rainbow-cycle-corridors/blob/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11/Rainbow/Block.lean) | 前者已构造一个单色块，后者抽出开打包消环集。块内两条边也必重色，故增加“全图合计至多一边”只是旧构造的直接推论。$130,131$ 和带对数的上界均沿用。新用途是找出一个全局限制并证明它在指定图族已经足够 |
| §§3–4 两个邻域之间的条件选择 | [共点环与长路 6e25c99 的 Connect](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Connect.lean) 和 [环链的 Roads](https://github.com/QingCaiA/rainbow-cycle-corridors/blob/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11/Rainbow/Roads.lean) | 原证处理同一小色邻域内到根的两步收尾，也可单独连接一对高度根。现在两个中间点候选集可各自缩小、重叠，失败时允许各点选择自己的两类禁集。用双向标记得到至少一个方向几乎全好。之后选最后一个根、固定其深层、在入邻根的成功子集上递归，从而能反复按非降序选择。锦标赛平均度数和单集合剥层本身都是初等步骤 |
| §5 标号与实现 | [森林长路径 6e25c99](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Grove.lean)、[多根延伸 7243d61](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158) | 旧森林法可以在所有原始边至少三步时逐条生长，后一工作在$k^{4/3}$ 量级上扩展书图与宝石图。这里允许森林边直接保留。在一个普通点同时使用至多一条旧森林边和一条指定辐条。由所有者深度给出初始秩，在挂环时用开打包防止预留秩冲突，得到可反向嵌入的消去顺序 |
| §6 充要定理 | [多环仙人掌 6e25c99](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233)、[环链 ca5cbb7](https://github.com/QingCaiA/rainbow-cycle-corridors/tree/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11)、[阶梯 6a59057](https://github.com/QingCaiA/quota-staircases/tree/6a5905791a0aa7bbe87cc65040032f61ff816db0) | 两环、单点花束、长连接森林和若干双端例已有最高阶。七点三角形链、距离二双重花束及部分星形中心例已有更精确的低阶。本次把允许任意森林连接、任意根分布和任意花瓣长度的情形转成单一图内检验。中环有两个不同非树接点的一般环链不在正向假设中。根总量估计、整配额构造与所有含环目标的共同上界直接复用 |
| §7 非连通乘数分离 | [并图 ee0198f](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7) | 已核对为公开版本。其带单色删除余量的证书可按分量拼接，给出菱形、花束、宝石等并图的阶。旧结果没有只凭各自阶进行拼接。这里直接按消环集的内部边数记账，并在一个八点目标及任意固定至少两份副本上证明分离。八点图单份的阶已由双端距离一得到。反例针对去掉额外假设后的推测，未推翻原定理 |

## 三、其他边界与例外

* [伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)、[蝴蝶](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[任意风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)给出根估计的历史背景。仅有一组共点环时可以选该中心，既有证明不需本次的有序选择。
* [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[书脊粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)、[完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)、[共端路径改长](https://github.com/QingCaiA/rainbow-theta-quotas/tree/a79b93ea0daff5dfdb3e7b793969c2c1be15ecea)和[完整路径分界](https://github.com/QingCaiA/rainbow-theta-order/tree/db0d63bd24b1065ad6c1060d54777413e96e02c4)说明只要允许多条共端短路，就还要控制其容量。三页书和 $K_{2,4}$ 都能删一顶点消环，实际阶均为 $k^{4/3}$。两本菱形书只共一脊端点也能降阶。不能删除本次充分条件里的结构范围。
* [九点线性例](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[划分障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7)、[同书异阶](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)、[满边数全邻点](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[缺口预算](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)、[最后列与双根](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9)从低阶出发。后者在至少 $2m-4$ 边时得到必要的反馈点或相邻反馈点对等限制。本次测试可用于稀疏图，不要求总边数接近 $2m-3$。没有把通过旧划分当成充分条件。
* [三角形树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)、[树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)与 [2-树分类](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)含 $k^{5/4}$、$k^{4/3}$ 等阶。本文在负向只报告严格低于三角形阶的上界。
* [短路计数](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102)、[矩形强迫](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe)、[有根转移](https://github.com/QingCaiA/rainbow-path-transfer/tree/34757c4be5f19607a01bd9df0a77bd94a26bc66a)、[一重细分](https://github.com/QingCaiA/rainbow-forest-subdivisions/tree/a60553a2f1ffa507e20d0d59b7fab01b29cf9623)、[共同次序](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16)、[长细分](https://github.com/QingCaiA/rainbow-subdivision-stability/tree/15d18b9543513e3e04defcd82c6baea94dd54122)是相关的路径与标记工具。任意底图的长细分已有最高阶。本次的两个指定集合控制下一步的两条边，允许在森林中继续接枝，不假设所选点对间每种长度都可用。未将不同精确染色中拉回的标签视为同一组。

## 四、查新方法与限度

1. 结构术语已有独立文献。[Henning、Slater，1999 年 2 月 28 日](https://combinatorialpress.com/jcmcc-articles/volume-029/open-packing-in-graphs/)定义开打包。[Bonamy 等，2017 年 7 月 28 日](https://arxiv.org/abs/1707.09383)研究独立反馈点集。独立性仍允许有共同邻点。本次并图中的零内部边条件同时要求开打包。没有把图论术语、反馈点集、消去顺序、双计数或取入度平均当作新概念。
2. 检索普通网页、arXiv 论文和作者目录，使用原题英文全名、编号、prescribed colour distribution / color class sizes、rainbow H-free、Gallai、degeneracy two、feedback vertex set / decycling、open packing、independent feedback vertex set、cactus、bouquet、windmill、disjoint union、rooted forest、quota threshold、rainbow trees 及中文近义组合。区分了正常边染色中的彩虹树、反 Ramsey、随机图计数与逐个实现给定色数表的问题。
3. [OpenAlex 原题记录](https://openalex.org/W4386655748)本次返回被引数字段 0，按该 ID 查询引用列表也未返回新线索。Semantic Scholar 的引用接口返回 HTTP 429。Crossref 题名检索前五项均非原题。索引可能合并失当或滞后，这些现象无法确定没有引文或期刊版。
4. 通过 GitHub 官方接口检索 Lean 的 rainbowColorThreshold、2309.05606、rainbow H-free、forest + rainbow + RootSupply、rainbow + feedback vertex + quota 及 TeX 的 rainbow H-free，均未命中。已知阳性对照也漏检。随后按固定版本直接读取 [Google DeepMind 公开形式化 07aeb63](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)中的 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 与 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。那里用扩展自然数表示阈值和无穷，本文对相应类别直接证明实际最小元存在。未复用其代码，未形式证明两个软件库等价。

**判断。** 本次未找到先于所列版本、直接给出森林任意挂环的最高阶充要条件、上述双邻域选择与有序嵌入组合、八点图任意重复的严格阈值分离的外部文献。直接来自已有单色块的加强和从集合定义得到的并图运算不宜单独夸大。数学证明、证明组织和形式化实现分别评价。检索无法排除异名、同期、未索引或无法访问的工作，也不确认全球首创、首次形式化、独立同行评审或达到某一期刊标准。
