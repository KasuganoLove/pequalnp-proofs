# 124910 NN 单文件装配

## 当前推进路线：固定初始输入与预算投影

新增 `assemble124910_ni.py` 装配 NI 路线，默认写入独立的 `input-roots/` 目录，不覆盖下述已验证的52-lane快照。

```bash
python pnp-dec2/not-budget-assembly/assemble124910_ni.py --compile
```

这个条件核心已经完整实编：395310字节，46.734秒，exit0，无警告；官方 `outside-read.py` 输出 `PLAIN`。独立公理审计确认只有标准的 `propext`、`Classical.choice`、`Quot.sound`。精确报告与日志位于 `input-roots/V_meta_124910__k14.assembly.json`、`input-roots/V_meta_124910__k14.build.log` 和 `input-roots/axioms.log`。

辅助定理 `exact14_of_input_refutations` 只有以下显式条件：

```lean
(hInputs : ∀ I ∈ RootProjection.mainInputSets,
  RootProjection.RefutesInputN I Base.CELL_FULL 13 1)
```

`MainRootLists` 已内核验证：零主lanes产生的56个根均被这56组初始输入覆盖。这个条件尚需由真实子矩阵数值证书及保持预算的投影/运输证明填入；条件核心不是完整官方证明。

NI装配保留 `prove_nodeNI`，裁掉旧 `prove_nodeN`、`prove_nodeNN` 及重复的上游包装，但保留 `SubRefuteN`、`oneNotLower14_of_refute`、`buildN_to_old` 和 `SubRefuteN_of_SubRefute`。默认保留零个baseline数值节点；只在证书实际需要时指定旧证明种子或引用文件，其传递依赖才会加入。例如，目前冻结I2007子证书的唯一旧全局引用为 `sub_137`，其闭包只有7个节点。

```bash
python pnp-dec2/not-budget-assembly/assemble124910_ni.py \
  --output pnp-dec2/not-budget-assembly/input-roots-with-cert/V_meta_124910__k14.lean \
  --baseline-seed sub_137 \
  --input-permutation \
  --extra-module path/to/RestrictedI2007Certificate.lean
```

可重复提供 `--baseline-references PATH`，由真实证书内出现的旧 `sub_i` 引用生成闭包。额外研究命名空间可用 `--map-namespace PEqualNP.Research.Name=Name` 映射到目标辅助命名空间下。`--input-permutation` 只加入通用 `buildN_map` 和输入置换运输，不引入无关的row3/row5数值下界。

当前更小的最终接口可加 `--projection-certificates`：装入 `ProjectionCertificates` 和 `MainProjectionCertificates`，以已经内核验证的有限覆盖表把56个输入义务压成15个投影证书条件。对应辅助定理为 `exact14_of_projection_certificates`，唯一参数是 `∀ c ∈ mainProjectionCertificates, ProjectionValid c`；最终证书的默认名称改为 `projection_certificates_checked`。已有16个I2007子证书和旧sub137闭包的扩展示例位于 `input-roots-projection/`，当前411656字节并通过官方PLAIN静态检查；此扩展示例尚未完成整个文件的重新内核编译，不能混用基础395310字节版本的编译记录。

提供 `--certificate PATH` 时，片段必须有无条件的 `PEqualNP.Outside.V_meta_124910__k14_aux.input_refutations_checked`，类型正是上述 `hInputs` 条件；或通过 `--certificate-lemma` 指定同一目标命名空间下的等价名称。只有此时才生成官方最终定理。所有数值证明仍需通过完整内核编译，工具不会把候选JSON中的结果当作公理。

## 保留的旧路线快照

`assemble124910.py` 只读取原始证明模块，写入独立候选；不修改仓库和已经验证的模块。当前使用带固定总 NOT 预算的 LaneInvN / prove_nodeNN 链。

## 默认模式：明确保留尚未完成的证书条件

```bash
python pnp-dec2/not-budget-assembly/assemble124910.py
```

默认主 lanes 为 `root2007-selected-lanes.json` 的49条既有 checked 下界，加上：

- row3：mask 68702961663，要求至少13门；
- row5：mask 1073741823，要求至少13门；
- col5：mask 33814345695，要求至少13门。

总计52条。脚本逐项核对选择文件的名称、mask和门数是否与 `nodes.json` 一致。子矩阵证明未提供时，辅助 exact14 定理有两个显式参数：

```lean
(hNewLanes : ∀ p ∈ newLanes, Search.SubRefuteN p.1 (p.2 - 1) 1)
(hBoolean : Compute.runNodeN true Base.CELL_FULL 13 1 allLanes = true)
```

这里没有官方主定理，没有占位证明或新公理；当前默认文件不能作为已经完成的证明提交。参数 `hNewLanes` 不是已经证明的数值结果。

## 先填入子矩阵证书

子矩阵证书片段应在目标辅助命名空间中提供无参数定理：

```lean
PEqualNP.Outside.V_meta_124910__k14_aux.newLanes_checked :
  ∀ p ∈ newLanes, Search.SubRefuteN p.1 (p.2 - 1) 1
```

可使用已核验的 `RowSymmetry.row5_of_row3`，从 row3 的预算下界推出 row5，避免重复计算。这个运输定理保持门数和 NOT 预算；它不要求 unrestricted 下界。

```bash
python pnp-dec2/not-budget-assembly/assemble124910.py \
  --lane-certificate NewLaneCertificates.lean \
  --lane-certificate-lemma PEqualNP.Outside.V_meta_124910__k14_aux.newLanes_checked \
  --compile
```

此时生成的 `exact14_of_computation` 只有 `hBoolean` 一个参数。没有真实的子矩阵证书时，不能声称这个单参数形式已经获得完整证明。

## 再填入主数值证书并生成官方主定理

主证书片段提供无参数定理：

```lean
PEqualNP.Outside.V_meta_124910__k14_aux.computation_checked :
  Compute.runNodeN true Base.CELL_FULL 13 1 allLanes = true
```

可以使用已经证明的分块组合引理，但每个数值块都必须有真实的内核证明。

```bash
python pnp-dec2/not-budget-assembly/assemble124910.py \
  --lane-certificate NewLaneCertificates.lean \
  --certificate ComputationCertificate.lean \
  --compile
```

只有同时提供子矩阵证书和主证书，脚本才追加官方主定理 `PEqualNP.Outside.V_meta_124910__k14`。主陈述直接取自领取记录的 template，以14替换两个 VALUE 空位。

证书片段用 `namespace PEqualNP.Outside.V_meta_124910__k14_aux` 及具名 `end` 包裹。在其内部使用 `Base`、`Budget`、`Compute`、`Search`、`RowSymmetry` 子空间。额外验证过的证明模块可用重复的 `--extra-module PATH` 加入；所有定义最终都会被平铺到同一目标辅助命名空间下。

## 装配范围和合规约束

- 只留下开头的 `import PEqualNP.Defs`。
- 所有辅助声明在一个目标 `_aux` 外层命名空间内。
- 保留 baseline 的167个 checked 子矩阵下界及通用证明，去掉其 witness 和旧 unrestricted13 主定理。
- 裁掉被NN版本替换的研究定理 `step_kidsN`、旧 `noptN_complete` 链、旧 `prove_nodeN` 链。
- 保留共享定义 `liveTraceN_to_old`、`kidsN`、`stepN_eq`、`SubRefuteN`、`oneNotLower14_of_refute`。
- 装配完整的预算投影、ReachSnoc、LaneInvN、step_kidsNN、noptNN_complete、prove_nodeNN链和预算对称运输。
- 加入 checked AO14 门表及其 FanInTwo、ReadsBack、NOT数、门数和表示关系证明。
- 去掉全部注释和 `attribute [local instance]`；门运算相等判定显式使用项目的 `lineDegreeGateOpDecEq`。
- 检查512KiB限制、导入白名单、命名空间/section配对、局部数值选项、禁词和字符串。
- 实际运行官方 `tools/outside-read.py --all`，结果写入报告。

## 检验记录

`assembly-report.json` 给出精确候选 SHA256、源文件摘要、字节数、plain-file检查和所请求的完整编译结果；只有有对应 `compile.exit_code = 0` 的精确快照，才算完成该文件的整体验证。

`helper-axioms.log` 给出辅助定理的实际参数及公理列表；未补子证书时，应看到 `hNewLanes` 和 `hBoolean` 两个参数。`not-budget/lane-node-and-row-axioms.log` 覆盖 Node 桥梁与预算对称运输。

上一版417176字节、使用旧167 lanes的已编译条件候选及记录，保存在 `unrestricted_lanes_checkpoint/`。
