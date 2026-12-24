module
public import DCH.Unified.Merger.TwoPhaseEngine.PaddedRelease
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ColumnRay DCH.Unified.JoinDelete FingerTree24Mut
variable {t : State} {l h o : Heap} {v : ColumnRay.Window} {q z : ℕ}
  {pt : Point} {U : Finset Point}

def retainSign : Step R_tp 10 := .copy (port 18) (high 14)
def promoteRight : Step R_tp 10 := .seqList [
  .copy (high 2) (port 0),.copy (high 28) (port 24),.copy (high 30) (port 25),
  .copy (high 20) (high 16),.copy (high 21) (high 17),
  .copy (high 22) (high 18),.copy (high 23) (high 19)]
def advanceRight : Machine := .seq (port 27) (retainSign.toRoutine (port 27))
  (.seq (port 27) (releaseArm 0 29) (promoteRight.toRoutine (port 27)))

theorem promoteRight_runs :
    ∃ y, (promoteRight.toRoutine (port 27)).Runs t y 13 t.size ∧ y.heap = t.heap ∧
      bankRegs y 14 = bankRegs t 14 ∧
      ∀ vs q h, PaddedColumnTree (bankRegs t 2) (bankRegs t 28) (bankRegs t 30)
        (bankRegs t 20) (bankRegs t 21) (bankRegs t 22) (bankRegs t 23) vs q h → Padded y vs q h := by
  let a := ((t.put (port 0) (bankRegs t 2)).put (port 24) (bankRegs t 28)).put
    (port 25) (bankRegs t 30)
  let y := (((a.put (high 16) (bankRegs t 20)).put (high 17) (bankRegs t 21)).put
    (high 18) (bankRegs t 22)).put (high 19) (bankRegs t 23)
  have exec : promoteRight.exec t = some y := by
    simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [promoteRight,Step.seqList,Step.exec,Store.put,bankRegs,Fusion.reg_saved,high,y,a]
  refine ⟨_,(Step.sound _ _ exec).1,rfl,?_⟩
  simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) only [Padded,bankRegs,Fusion.reg_saved,
      Fusion.reg_low,high,y,a,Store.put,Function.update_self,Function.update_of_ne]
  exact ⟨True.intro,fun _ _ _ h => h⟩

def Inversion (t : State) (pt : Point) (U : Finset Point) :=
  (bankRegs t 14 = .nil ↔ roof (UpperChain U) pt.1 < pt.2) ∧
  ∀ arr : ColumnArray (UpperChain U), arr.Valid pt.1 →
    (arr.vertical pt.1).2 = roof (UpperChain U) pt.1

theorem advanceRight_runs (pair : Exact.Pair t v l h q z)
    (heap : t.heap = l ∪ h ∪ o) (dl : l.Disjoint h) (df : (l ∪ h).Disjoint o)
    (result : Exact.RoofResult t pt U) :
    ∃ y, advanceRight.Runs t y (C_col_free*(1+v.left.length)+16) t.size ∧
      Split y.heap h o ∧ Padded y v.right z h ∧ Inversion y pt U := by
  let u := t.put (high 14) ((low t).reg 18)
  have copy : (retainSign.toRoutine (port 27)).Runs t u 1 t.size := (Step.sound _ _ rfl).1
  have sign : bankRegs u 14 = (low t).reg 18 := Function.update_self ..
  have keep (i : Fin 32) (d : i.val ≠ 14) : bankRegs u i = bankRegs t i :=
    Function.update_of_ne (Fusion.slots_ne (i:=laneReg i) (j:=laneReg 14) d) ..
  have pu : Exact.Pair u v l h q z := by
    simp (disch := decide) only [Exact.Pair,keep]
    exact pair
  obtain ⟨g,m,p,_,left⟩ := pu.1.model
  obtain ⟨a,b⟩ := rows_disjoint_union_left.mp df
  obtain ⟨w,run,hp,bank⟩ := releaseArm_runs left
    ⟨heap.trans Finmap.union_assoc,rows_disjoint_union_right.mpr ⟨dl,a⟩⟩
  obtain ⟨y,go,hy,sy,tree⟩ := promoteRight_runs (t:=w)
  have same : bankRegs w = bankRegs u := funext fun _ => congrFun bank _
  rw [same] at sy tree
  refine ⟨y,(Routine.seq_runs (port 27) copy (Routine.seq_runs (port 27) run go)).mono ?_
    (max_le le_rfl (max_le le_rfl run.output_size)),⟨hy.trans hp,b⟩,tree _ _ _ pu.2,
    ?_,result.2.2.2⟩
  · simp only [p.parts,List.length_append,C_col_free];omega
  rw [sy,sign]
  exact result.2.1

theorem Inversion.updated {S T V : Finset Point} {H L : Finset Shortcut} {lo hi : ℝ}
    (i : SiteEnd S V L) (sign : Inversion t i.point U)
    (arr : ColumnArray (UpperChain U)) (model : RoofSite S T U H lo hi)
    (range : i.point.1 ∈ Set.Icc lo hi) (valid : arr.Valid i.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) L) :
    ∃ a : Updated T U H i, a.current.inversions = (if bankRegs t 14 = .nil then 1 else 0) := by
  obtain ⟨a,cmp⟩ := Updated.fresh i arr model range valid shrink
  exact ⟨a,by simpa only [sign.1,sign.2 arr valid] using cmp⟩

end DCH.Unified.Merger.TwoPhaseEngine
