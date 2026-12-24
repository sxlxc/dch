module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch
namespace Phase
variable {s t v : State} {xs : List SiteData} {b d : Queue} {limit rays picks : ℕ}

def resume (b d : Queue) : Queue :=
  ⟨d.todo,d.done ++ b.done,b.tested+d.tested,b.picked+d.picked⟩

theorem Reach.follow (h : Reach s xs t b) (more : Reach t b.todo v d) :
    Reach s xs v (resume b d) := by
  induction more with
  | base => simpa [resume,input] using h
  | @step a c u z p q l r w tail done tested picked sites spent k _ data pop out go ih =>
    have step := Reach.step ih data pop out go
    simpa only [next,resume,List.append_assoc,Nat.add_assoc] using step

theorem Valid.resume_at (ok : Valid s xs limit rays picks) (h : Reach s xs t b) :
    Valid t b.todo limit (rays-b.tested) (picks-b.picked) := by
  refine ⟨fun e => ok.zero (h.follow e),?_,fun e => ok.empty (h.follow e),
    fun e => ok.live (h.follow e)⟩
  intro v d e
  obtain ⟨size,a,c⟩ := ok.cap (h.follow e)
  simp only [resume] at a c
  exact ⟨size,by omega,by omega⟩

end Phase

open Phase

/-- Restart the drain at the actual new worklist. The residual budgets
exclude all ray visits and selections made by this dispatch. -/
theorem stepSiteRoutine_preserves_valid {s : State} {z : SiteData} {xs : List SiteData}
    {limit rays picks : ℕ} (ok : Phase.Valid s (z::xs) limit rays picks) :
    ∃ t u k sites spent p q l r w,
      stepSiteRoutine.Runs (ready s w) t k (s.size + extraSpace z (action z)) ∧
      Popped (ready s w) u z p q l r w ∧
      LocalOutput (ready s w) u t z l r w (action z) sites spent ∧
      body.Runs s t (k+6) limit ∧ spent ≤ rays ∧ selections (action z) sites ≤ picks ∧
      Phase.Valid t (pending (action z) sites ++ xs) limit
        (rays-spent) (picks-selections (action z) sites) ∧
      k + archiveReserve sites ≤
        siteReserve z + C_slice*spent + stepFee z := by
  obtain ⟨peak,ptr,p,q,l,r,w,row,data⟩ := ok.live .base
  obtain ⟨t,k,sites,spent,u,two,pop,out,pay⟩ := stepSiteRoutine_runs data
  have go : body.Runs s t (k+6) (s.size+extraSpace z (action z)) :=
    (Routine.seq_runs (port 27) (prepare_runs ptr row).1 two).mono (by omega)
      (max_le (Nat.le_add_right ..) le_rfl)
  have h := Reach.step (Reach.base (start:=s) (xs:=z::xs)) data pop out go
  obtain ⟨_,rc,pc⟩ := ok.cap h
  refine ⟨t,u,k,sites,spent,p,q,l,r,w,two,pop,out,go.mono le_rfl peak,?_,?_,?_,pay⟩
  · simpa [Phase.next] using rc
  · simpa [Phase.next] using pc
  simpa [Phase.next] using ok.resume_at h

end DCH.Unified.Merger.DisjointCoreTwoPhase
