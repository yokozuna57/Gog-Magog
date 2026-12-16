# Theorem index / 定理対応表

[English README](../README_by_ChatGPT.md) · [日本語 README](../README.ja.md)

The IDs follow the existing mathematical exposition. The Lean column reproduces the original correspondence (not necessarily a one-to-one logical equivalence of statements). A dash denotes no specific declaration in the original index. / 定理番号・依存先・Lean 対応は既存の原稿に従う。Lean の対応は必ずしも主張の一対一対応を意味しない。空欄は既存の対応表に特定の宣言がないもの。

| ID | English | 日本語 | Uses / 依存先 | Lean declarations / 宣言 |
|---|---|---|---|---|
| T0 | Doubly refined generalized Gog--Magog equality | 一般化 Gog–Magog 台形の二重精密等数性 | W1, W2, W3 | `krattenthaler`,  `gog_magog_card` |
| W1 | Exchange of the width-one statistics | 幅一のとき二つの統計を交換できる | TREE | `WidthOne.swap_spec`,  `width_one` |
| W2 | Equality of lower marked moments | 短い境界で一つ手前まで選んだ個数が等しい | E1, E2, R1, R2, AVG, K1, NORM | `CenterComparison.conjecture_of_centers` |
| W3 | Recovery of the missing highest moment | 欠けた最高次数を復元する | ZERO, BIN | `generalized_of_lower_moments`,  `TowerReduction.conjecture_iff_marked_coefficients` |
| TREE | Bounded sequences and forests | 有界な弱増加列を森へ移す | — | `WidthOne.forest_stats`,  `WidthOne.swap_spec` |
| ZERO | Lowering the wall | 右壁を一段下げたところの計数 | — | `at_zero_succ`,  `at_zero_initial` |
| NORM | Weight-preserving normalization | Lean の行リストと元の台形は統計を保って一対一に対応する | — | `PhysicalCard.count_eq_card`,  `PhysicalCard.physicalEquiv` |
| AVG | The reflection averaging identity | 向き付き中心を足すと終端因子の交代和になる | SIGNR | `CenterComparison.signed_sum` |
| BIN | Triangular binomial inversion | 二項係数の三角形を下から解く | — | `Taylor.recover_lower_and_constant` |
| E1 | Gog residue formula | Gog の二つの印をもつ留数表示 | EGROW, EGEND, ECAP, KDET | `TW10Conclusion.gog_R1` |
| E2 | Magog residue formula | Magog の二つの印をもつ留数表示 | EMCT, EMDET | `MagogAllOrders.magog`,  `MagogPhysicalRepresentation.closed_full` |
| K1 | Reflection kernel identity | 終端核の反射和は等しい | KDET, K2, K3, K4 | `GogFold.folded_of_terminal` |
| R1 | Change of Gog residue centers | Gog の全座標で中心を移せる | R3, R4, R5, KDET | `GogGeneralCenters.signed_center` |
| R2 | Change of Magog residue centers | Magog の全座標で中心を移せる | R6, R7 | `magog_signed_center` |
| EGROW | Equal-width row growth | 同じ幅の行を一枚ずつ加える | ETR | `GogPhysicalTransfer.value_succ`,  `GogRowTransfer.transition` |
| EGEND | Attach a terminal triangle | 終端の波に三角形を付ける | EPROJ, ECON | `TW10TerminalProject.natural`,  `TW10Conclusion.gog_R1` |
| EMCT | Free-endpoint constant term | 自由端点の重み付き定数項 | BLW, EMCOL, EMPATH | `MagogPhysicalRepresentation.closed_full`,  `MagogAllOrders.magog` |
| EMDET | Reflection representation of the branch determinant | 二つの枝を反射交代式に直す | BD | `MagogDeterminant.magog_reflection_det`,  `MagogDensity.density_factor` |
| K2 | Edgewise Magog reflection | Magog の反射を辺ごとに計算する | BSCH, KEDGE | `GogFold.cleared_magog` |
| K3 | Reflection of the Gog terminal determinant | Gog の反射を終端行列式で計算する | K5 | `GogFold.clear_alternant` |
| K4 | Product of the boundary factors | 二つの初期行因子の積を求める | KPROD, KDET, KODD | `IOTZProof.A6_marked_coordinates`,  `IOTZProof.A6_marked_odd_coordinates` |
| R3 | Exact moving residues imply center invariance | 動く極の原始関数から符号付き中心不変性を得る | R10, R11 | `GogPairedResidues.outer_defect`,  `GogGeneralCenters.signed_center` |
| R4 | Three moving-pole families | 三曲線での留数は相手の変数で積分できる | R8, R9, R12 | `TW10FirstPartner.moving_of_first`,  `GogResidue10Primitive.primitive_of_support` |
| R6 | Matching decomposition of the Magog density | 一つの係数は一辺ごとの積の有限和 | R13, BSCH, R14, BS, BD | `MagogCollision.center_of_assignments` |
| R7 | Oriented residues of an edge | 一辺の四つの中心は向きを入れると一致する | R15, R16, BR | `MagogCollision.edge_four_centers`,  `MagogMatchingResidue.assignment_centers` |
| R5 | Local moving-pole cancellation | 動く極を二方向から展開する局所補題（自然言語と形式証明で異なる手順） | BR, R8, R9, R10, R11, R12, R17 | `GogPairedResidues.lift_part` |
| ETR | Row transition with a moving upper wall | 右の壁が一つ動くときの行和 | ECUT | `GogRowTransfer.transition` |
| EPROJ | Coefficient projection onto a completion | 波から最後の行と左端の印を復元する | EINV, ECLIP | `TW10TerminalProject.natural` |
| ECON | Terminal completion determinant | 全ての終端三角形をまとめた行列式 | EPRNT, KSTAIR, ESER | `TerminalProjection.total_eq_det`,  `TerminalProjection.terminal_series_coeff` |
| EMPATH | Magog paths and endpoint determinant | 配列と交わらない経路の一対一対応 | ELGV | `PhysicalLGV.fixed_endpoint_physical` |
| EMCOL | Collapse of the unrestricted endpoint tail | 端点の余分な列を一列に集める | EMCOEF, EWALK, BS | `MagogQCount.eval_Q`,  `MagogWallWalk.prefix_coeff` |
| K5 | The terminal mark disappears after reflection | Gog の終端で印が消える | KSTAIR, ECAP, KDET, KTRI, BT | `GogFaceStaircase.reflected_minimal_wave`,  `GogFaceStaircase.terminal_iff_minimal_extension`,  `GogFacePermutation.terminal_of_first_face` |
| KPROD | Two-list Cauchy-type identity | 二組の座標についての Cauchy 型恒等式 | KIOTZ, BD, BP | `IOTZProof.iotz`,  `IOTZProof.cauchy_pf_odd` |
| R10 | Lifting a moving denominator | 移動する分母を持ち上げる公式 | BR | `GogPairedResidues.outer_defect` |
| R11 | Iterated residues annihilate exact forms | 完全な分数の反復留数は零 | BEX, BS, BR | `TowerReflection.residue_word` |
| R8 | Three rational substitutions | 最初の留数を三つの有理代入で計算する | R20, BS, BR | `GogResidue10Evaluation.kernel_first`,  `GogResidue10FirstPair.physical_face` |
| R9 | Rational primitives for the moving residues | 各枝の第一留数に有理原始関数を作る | R17, R18, R19, BR | `GogResidue10Primitive.primitive_of_support` |
| R12 | The one-coordinate infinity bound | 一つだけ無限遠に行くときの消滅（境界因子の扱いが異なる） | R27, KDET, BD, BS, BR | `GogInfinityPhysical.infinity` |
| R13 | Magog row factorization | 反射前の Magog 密度を一行ずつほどく | BD | `MagogPhysicalRepresentation.closed_full` |
| R14 | Exponents in the marked row | 重みを展開した一行の指数範囲 | BS | `MagogCollision.jet_mem` |
| R15 | Reciprocal moving-pole cancellation | 相反極で一度取ると次の留数が消える（端点の扱いが異なる） | BR, BS | `MagogCollision.iterated_edge_zero` |
| R16 | Polynomial after the first zero-center residue | 原点での一回の留数は相手の多項式になる | BS, BR | `MagogCollision.edge_four_centers` |
| ECAP | Capped initial row and marked Pfaffian | 有限の初期行と印付きパフィアン | EFH, ETAIL, EPFUP | `GogInitialAllWidths.capped` |
| EINV | Strict-row coefficient orthogonality | 狭義に並ぶ二列の係数は一致を判定する | EVAN, BD | `TW10Eliminate.nonfixed`,  `GogTerminalInversion.initial` |
| ECLIP | Fiber size under clipping at one | 1で切り上げた完成の逆像を数える | BS | `TerminalClipping.fibre_eq_outside`,  `TerminalFibreCard.fibre_card`,  `TW10TerminalLeft.single_left` |
| EPRNT | Summing all possible parents | 一つの子から遡る全ての親の和 | ECUT, BS | `TerminalProjection.sum_parents`,  `RowBranching.normalize_cuts` |
| ESER | Recovering multivariate coefficients | 実数で得た終端等式から多重係数を回収する | BA, BT, BS | `TerminalProjection.terminal_series_coeff` |
| ELGV | Weighted nonintersecting paths (LGV) | 非共有な道の重みの行列式（LGV） | BD | `StripLGV.weighted_lgv` |
| EWALK | One-path count with ceiling and floor marks | 床と天井で印を付けた一経路の値 | EHALF | `MagogWallWalk.walk_closed`,  `MagogWallWalk.floorPrefix_closed` |
| EMCOEF | Branch coefficient versus path count | 枝の定数項を物理的な一経路数に直す | EWALK, BS | `MagogQCount.tail`,  `MagogRowComparison.scaled_entry`,  `WallMomentExchange.exchange` |
| KEDGE | Reflected edge invariant | 一辺から出る不変量 | — | `Reflection.magog_edge` |
| R17 | Cancellation of third-coordinate denominators | 第三の文字による分母はすべて消える（重根の扱いが異なる） | R21, R22, R23, R24, BS | `GogMixed10Physical.support` |
| R18 | Marked endpoint bound | 一つの座標が遠ざかる端点での重み付き評価（重みの扱いが異なる） | R25, R26, BS | `GeneralMovingEndpoint.normal_form`,  `GeneralPhysicalEndpointJets.physical_jet`,  `GogResidue10Endpoint.chart_first_residue` |
| R19 | Infinity via partner exchange | 相手との交換で無限遠を既知の端点に移す | R18 | `GogResidue10Exchange.value_exchange`,  `GogResidue10PartnerInfinity.physical_infinity` |
| R20 | Removing apparent diagonal poles | 境界行列の見かけの対角極を消す（商の構成が異なる） | BD | `GeneralAlternantFactor.cleared_H_factorfi` |
| R27 | Highest degree from the Pfaffian | 境界のマッチング表示から読む最高次数 | BP, BS | `GogInfinityDegree.initial` |
| ECUT | Adjacent violations cancel under antisymmetrization | 隣接違反が順列の交代和で消える | BS | `RowBranching.normalize_cuts`,  `GogRowTransfer.transition` |
| EVAN | A coefficient has a large power in one partner | 余分な順列の次数を一つの変数に集める | BD, BS | `GogTerminalPartial.positive_coefficient`,  `GogTerminalPartial.block_zero` |
| ETAIL | The reflected suffix vanishes | 二個以上の末尾を反射すると消える | K14, BD, BP | `InitialTail.folded_tail_zero` |
| EFH | Modified Littlewood identity | 変形した Littlewood 恒等式を削除の帰納で示す | EFRA, EPCO, BS | `FHGeneralIdentity.general` |
| EPFUP | The left mark as a Pfaffian update | 左端の印をパフィアンの辺に吸収する | KLIN, BP | `FHMarkedExpansion.expand` |
| EHALF | Closed form for ceiling half-line walks | 天井だけを持つ道の閉じた式 | BS | `MagogWallWalk.walk_closed` |
| KDET | Boundary determinant and reflection invariance | 印付き初期行の行列式と反射不変性 | KLIN, K14, KNODE, KODD, BT | `IOTZProof.A3_marked_coordinates`,  `IOTZProof.A3_marked_odd_coordinates`,  `IOTZProof.mask_initialFactor_all` |
| KSTAIR | Staircase exponents and terminal determinant | 階段の指数から作る終端行列式 | KALT, BS | `ConfluentCauchy.endpoint_antisym` |
| KTRI | Reflected Vandermonde | 反射した Vandermonde の最後の列 | BD, BCB | `TerminalAlternant.evaluation` |
| R21 | Two-row collision reduces the width | 境界行列の二行が衝突すると幅が二つ減る（符号の扱いが異なる） | BD | `GeneralCollision.R3_on_orbit` |
| R22 | Reflection and permutation factors of the alternant | 反射と交換の符号から生じる因子（行ごとの整理と全体の整理） | BD | `GeneralAlternantFactor.Z_factor` |
| R23 | Third-coordinate factor identity | 第三変数の六因子と二体の例外点を割り切る | — | `GogMixed10Factors.cancel_one` |
| R24 | Simultaneous terminal divided differences | 重根に対応する全ての行で差商を同時に取る | BD, BS | `GogMixed10Det.slope`,  `GogMixed10Det.simultaneous` |
| R25 | Joint-origin bounds for two factors | 境界二因子の重み全次数に共通な上界 | R21 | `GeneralCollision.initial_endpoint_squared`,  `GeneralZEndpoint.Z_chart`,  `GeneralR5.R5_squared` |
| R26 | Terminal determinant endpoint bound | 終端の二行の発散を一度の行加算で消す | R24, BD | `GeneralGEndpoint.left_chart`,  `GeneralGEndpoint.determinant_chart` |
| EFRA | Deletion coefficient identities | 削除係数の二つの部分分数恒等式 | BT | `GogFaceFHInterpolation.column_sum`,  `GogFaceFHInterpolation.kernel_column` |
| EPCO | Contraction of Pfaffian cofactors | パフィアン余因子の縮約 | BP | `GogFacePfContraction.at_vertex`,  `FHDeletionInduction.identify` |
| KIOTZ | Even two-determinant identity | 偶数サイズの二行列式恒等式 | BT, BP, BD | `IOTZProof.iotz` |
| K14 | The unmarked initial factor | 印を消した初期行の全幅の値 | KIOTZ, BD, BP | `IOTZProof.A3_zero`,  `IOTZProof.A3_zero_odd` |
| KLIN | Affine Pfaffian update | Pfaffian の一次の更新（証明戦略の差） | BP | `IOTZProof.pf_rank_two` |
| KNODE | Interpolation node reduction | 一つの補間点で次元を一つ下げる | KLIN, BP, BD | `IOTZProof.normalized_H_at_node`,  `IOTZProof.numerator_at_node` |
| KODD | Odd-width specialization | 補助点による奇数幅の特殊化（証明戦略の差） | BD, BP | `IOTZProof.A3_marked_odd_coordinates`,  `IOTZProof.A6_marked_odd_coordinates` |
| KALT | Determinant antisymmetrization in two lists | 二文字の交代式を一列ずつ削る | BD | `ConfluentCauchy.alt_eq_det` |
| BD | Determinant identities | 行列式の交換・展開・Vandermonde の積 | ROOTS, IND | — |
| BCB | Cauchy--Binet | 積の行列式を全ての中間添字で展開する | BD | — |
| BP | Pfaffian expansion and minor summation | ペアの展開と Pfaffian の小行列式和 | BD | — |
| BSCH | Schur Pfaffian | Schur の二変数核の積公式（証明戦略の差） | BP, ROOTS | `Schur.pf_kernel`,  `SchurLastBorder.kernel_odd` |
| BLW | Free-endpoint Vandermonde sum | 端点を全て動かした Vandermonde の和（証明戦略の差） | BP, BSCH, SER0, ROOTS | `LittlewoodFinite.recurrence`,  `LittlewoodRecurrence.interpolation`,  `LittlewoodSeries.coefficient` |
| BS | Division of series | 分母の定数項で係数を順に割る | SER0 | — |
| BT | Interpolation and specialization | 補間・分母払い・消える因子 | ROOTS | — |
| BA | Absolute convergence | 絶対収束する母関数から形式的な係数へ | SER0, LIMIT | — |
| SIGNR | Reflection sign | 反射した式の原点と向き付き中心 | SER0 | `CenterComparison.mask_residue` |
| BR | Rational residues and primitives | 単純極の係数・有理原始関数・無限遠 | ROOTS, SER0, DIF | — |
| BEX | Exact iterated residues | 他の変数での微分と固定中心の係数は交換する | BR, SER0 | `RationalTowerResidue.residueAt_coordinate` |
| ROOTS | Factor theorem and root bound | 多項式の根・割り切れること・補間の一意性 | — | — |
| SER0 | Formal series and geometric sums | 多項式・係数列・等比和 | — | — |
| LIMIT | Tail bounds | 上限と絶対値で尾の和を抑える | — | — |
| IND | Induction and sign cancellation | 帰納法と二つずつの打ち消し | — | — |
| DIF | Formal derivatives | 積・商・代入を一次の係数で微分する | — | — |
