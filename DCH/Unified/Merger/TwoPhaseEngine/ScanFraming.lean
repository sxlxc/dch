module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanNewRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}
variable {xs : List ℕ} {k : ℕ}
open GuardWindowBridge Schedule
variable {frame : Heap} {i₁ i₂ : Event} {mid : State}

theorem projected (reg : Region g h xs) (i) (mem : i ∈ h) : h.lookup i = g.lookup i := by
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  exact rd.trans (reg.keep _ _ rd).symm

theorem logged_frame (reg : Region out.heap frame xs) (ids : List ℕ)
    (grow : Region frame base (ids ++ eventRows i₂ ++ eventRows i₁))
    (first : Logged x sd h τ false e a u mid events i₁)
    (second : Logged x sd h τ true f b mid v (i₁::events) i₂)
    (prior : Log base events) (log : Log out.heap (i₂::i₁::events)) :
    Log frame (i₂::i₁::events) := by
  have old := prior.mono grow.keep
  have mem (k) (m : k ∈ eventRows i₂ ++ eventRows i₁) : k ∈ frame := by
    apply (grow.domain k).mpr
    left
    rw [List.append_assoc]
    exact List.mem_append_right _ m
  refine ⟨log.unique,?_,?_,log.links⟩
  · intro item m
    rcases List.mem_cons.mp m with rfl|m
    · rw [projected reg _ (mem _ (by simp [eventRows]))]
      exact log.live _ List.mem_cons_self
    rcases List.mem_cons.mp m with rfl|m
    · rw [projected reg _ (mem _ (by simp [eventRows]))]
      exact log.live _ (by simp)
    exact old.live _ m
  intro item m
  obtain ⟨_,_,_,_,_,one⟩ := first
  obtain ⟨_,_,_,_,_,two⟩ := second
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,two.sep,mem _ (by simp [eventRows])⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,one.sep,mem _ (by simp [eventRows])⟩
  exact old.dividers _ m

theorem Deleted.registers (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) :
    saved u (arg 9) = .nil ∧ saved u (arg 1) = saved s (arg 1) ∧
    saved u (arg 4) = saved s (arg 4) ∧ saved u (arg 3) = saved s (arg 3) := by
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  obtain ⟨_,pop,bank,_⟩ := fork
  rw [right.bank]
  simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _) only
    [Fusion.reg_saved,Phase.ready,aimCut,advanceChild,Store.put,Function.update_of_ne,
      Function.update_self,true_and]
  simp only [←Fusion.reg_saved,left.bank]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,aimCut,
    stashHead,reload,Store.put,Function.update_of_ne]
  simp only [←Fusion.reg_saved,bank,pop]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,
    Function.update_of_ne,and_self]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
