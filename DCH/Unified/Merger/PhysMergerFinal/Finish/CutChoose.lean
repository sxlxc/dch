module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutFocus
import Mathlib.Tactic

/-! Read the exact two renewal banks from an optional retiring cut.
The nil case uses the corresponding list head in the shared root. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}

open FingerTree24Mut (Step)

def chooseStep (d : Bool) : Step (16+16) 10 :=
  .ifEq 0 8 (.seqList [.read 9 (cutHeadField d) 0,.copy 0 4,.copy 0 10])
    (.seqList [.copy 0 4,.read 0 7 5,.read 0 2 10,
      .read 0 8 22,.read 22 6 22,.read 0 9 27,.read 27 6 27])

def choose (d : Bool) := (chooseStep d).toRoutine 8

def seed (root : ℕ) (ans : Word) (g : Heap) : Store (16+16) 10 :=
  Banks.store ![ans,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.ptr root,.nil,.nil,.nil,.nil,.nil,.nil]
    (fun _ : Fin 16 => .nil) g

def Choice.registers (z : Choice job d) (g : Heap) := Banks.store z.fingers (trimReg z.vs) g

theorem Choice.Focus.exec {z : Choice job d} (ok : z.Focus g i) :
    (chooseStep d).exec (seed root (.ptr i) g) = some (z.registers g) := by
  obtain ⟨c,lo,hi,mid,_,_,span,_,_,r,l,h,rd,lk,rk,l8,r9,l6,r6,words⟩ := ok
  have trim : trimReg z.vs = ![.nil,.nil,.nil,.nil,.nil,.nil,.ptr lo.addr,.nil,.nil,.nil,.nil,
      .ptr hi.addr,.nil,.nil,.nil,.nil] := by
    rw [span]
    have e : laneTail (lo :: mid ++ [hi]) = some hi.addr := by
      rw [laneTail,List.map_append,List.map_singleton,List.getLast?_concat]
    rw [trimReg,e]
    rfl
  rw [registers,words,trim]
  have head : (seed root (.ptr i) g).reg 0 = .ptr i := rfl
  have nil : (seed root (.ptr i) g).reg 8 = .nil := rfl
  have heap : (seed root (.ptr i) g).heap = g := rfl
  simp +decide [chooseStep,Step.exec,Step.seqList,Store.put,head,nil,heap,rd,lk,rk,l8,r9,l6,r6]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem Choice.exec_idle (a : View job d g) :
    (chooseStep d).exec (seed root .nil g) = some ((Choice.idle job d).registers g) := by
  obtain ⟨r,rd,words⟩ := Choice.idle_fingers a
  rw [registers,words]
  have head : (seed root .nil g).reg 0 = .nil := rfl
  have nil : (seed root .nil g).reg 8 = .nil := rfl
  have top : (seed root .nil g).reg 9 = .ptr root := rfl
  have heap : (seed root .nil g).heap = g := rfl
  simp +decide [chooseStep,Step.exec,Step.seqList,Store.put,head,nil,top,heap,rd]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem choose_runs (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : HeapSub job.ext g) {ids : List ℕ}
    (known : ids ⊆ (job.data.cuts d).map Cut.addr) (single : ids.length ≤ 1) :
    ∃ z : Choice job d, (choose d).Runs (seed root (front ids) g) (z.registers g)
      (chooseStep d).cost g.keys.card ∧ z.cs.map Cut.addr = ids ∧
      (z = Choice.idle job d ∨ ∃ i, z.Focus g i) := by
  cases ids with
  | nil =>
    have step := Choice.exec_idle ((view_ext actual edit d).sub sub)
    exact ⟨_,(Step.sound _ 8 step).1,rfl,.inl rfl⟩
  | cons i ids =>
    cases ids with
    | nil =>
      obtain ⟨z,ok⟩ := Choice.focus actual edit sub (known List.mem_cons_self)
      refine ⟨z,(Step.sound _ 8 ok.exec).1,?_,.inr ⟨_,ok⟩⟩
      obtain ⟨_,_,_,_,e,addr,_⟩ := ok
      simp [e,addr]
    | cons => simp at single

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
