module
public import DCH.Unified.Merger.TwoPhaseEngine.JobCertificate
public import DCH.Unified.Merger.TwoPhaseEngine.MixedDrain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Dispatch Phase

private theorem children_count {s u t : State} {z : SiteData} {l r w : Word} {sites : List SiteData}
    {spent : ℕ} {act : Action} (out : LocalOutput s u t z l r w act sites spent) :
    (pending act sites).length + (stored act sites).length = 1 + selections act sites := by
  have size : sites.length = 1 + selections act sites := by
    cases out with
    | probe _ _ shape =>
      rcases shape with ⟨len,_⟩|⟨x,y,rfl,_⟩
      · simp [selections,len]
      rfl
    | _ => rfl
  unfold pending stored
  split <;> simpa using size

theorem Mixed.Drained.count {s t : State} {sites : List SiteData} {res : Phase.Queue}
    {rays picks : ℕ} (drained : Drained s sites t res rays picks) :
    res.done.length = sites.length + res.picked := by
  have count {u b} (seen : Visit s sites u b) :
      b.todo.length + b.done.length = sites.length + b.picked := by
    induction seen with
    | base => rfl
    | step _ arr _ _ ih =>
      obtain ⟨_,_,_,_,_,_,_,out⟩ := arr.data
      obtain ⟨_,turn⟩ := out.output
      have := children_count turn
      simp only [Phase.next,List.length_append,List.length_cons] at ih ⊢
      omega
  simpa only [drained.empty,List.length_nil,Nat.zero_add] using count drained.reach

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U} {τ : Params}
  {p q : SiteEnd S T H} {s : PayloadState S} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)}

private theorem leaves (run : CellTrace W p q s bs es) (ord : p.Ordered q)
    (pos : ∀ x ∈ Set.Ioo p.point.1 q.point.1, roof (UpperChain S) x < roof (UpperChain U) x) :
    bs.length = 1 + es.length := by
  induction run with
  | zero eq => exact (ord.1.ne eq).elim
  | pause => rfl
  | select _ _ _ _ left right _ _ ih il =>
    have l := ih left (fun x hx => pos x ⟨hx.1,hx.2.trans right.1⟩)
    have r := il right (fun x hx => pos x ⟨left.1.trans hx.1,hx.2⟩)
    simp only [List.length_append,List.length_cons]
    omega
  | invert _ _ _ _ hit =>
    exact ((hit.polarity _ ⟨hit.left.2,hit.right.1⟩).not_gt
      (pos _ ⟨hit.left.1.trans_lt hit.left.2,hit.right.1.trans_le hit.right.2⟩)).elim

theorem Refine.Forest.count {js : List (Refine.Job S T H)} {ys : List SiteData}
    (forest : Refine.Forest W τ js ys es) : ys.length = js.length + es.length := by
  induction forest with
  | nil => rfl
  | cons valid run rows _ ih =>
    have len := (rows.length_eq.symm.trans (leaves run valid.1 valid.2.2))
    simp only [List.length_append,List.length_cons]
    omega

end DCH.Unified.Merger.TwoPhaseEngine
