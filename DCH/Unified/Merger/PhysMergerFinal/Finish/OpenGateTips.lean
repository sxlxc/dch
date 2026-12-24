module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOwnerPaths
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckRevised
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open Retiring
namespace OpenGates
open Indexing hiding Routed
variable {d e : Bool} {z z' : Cut} {l u v : Loc} {bank ls rs : Tip.Register} {i : ℕ}
  {row : TieBookWrapper.Row} {dst : Heap}
open Body

def Tips (xs : List Loc) (g : Heap) (z : Cut) :=
  ∃ l r, DisjointCore.Bracket xs z l r ∧
    ∃ row, g.lookup z.addr = some row ∧ row 8 = .ptr l.cache ∧ row 9 = .ptr r.cache

theorem transport {xs : List Loc} (old : Tips xs g z)
    (keep : ∀ row, g.lookup z.addr = some row →
      ∃ r, t.lookup z.addr = some r ∧ r 8 = row 8 ∧ r 9 = row 9) :
    Tips xs t z := by
  obtain ⟨l,r,br,_,lk,one,two⟩ := old
  obtain ⟨_,read,lo,hi⟩ := keep _ lk
  exact ⟨l,r,br,_,read,lo.trans one,hi.trans two⟩

theorem original (m : z ∈ job.data.cuts d) : Tips (job.data.lane d) job.ext z := by
  obtain ⟨_,l,u,br,_,row,rd,_,_,a,b⟩ := job.post.pins d z m
  exact ⟨_,_,br,_,rd,a,b⟩

theorem before (a' : Body q c) (s : Booked D k q ctx)
    (m : z ∈ job.data.cuts d) (no : Word.ptr z.addr ≠ q.selected.ls 5)
    (no' : Word.ptr z.addr ≠ q.selected.rs 5) :
    Tips (job.data.lane d) a'.run.base z := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  refine transport (original m) ?_
  intro row lk
  obtain ⟨t,mt,A,_⟩ := job.post.model.cuts _ _ m
  rw [A] at lk no no' ⊢
  have start := ctx.batch.retained s.built s.edit wl er q.selected.choice.west_
    q.selected.choice.east_ a'.run.rebuilt mt no no' List.mem_cons_self lk
  obtain ⟨r,rd,fields⟩ := a'.run.scrubbed.read _ _ start
  refine ⟨r,rd,?_,?_⟩ <;> rw [fields,ite_eq_right]
  · simp [rewriteCut]
  · simp +decide
  · simp [rewriteCut]
  · simp +decide

theorem indexed (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (m : z ∈ job.data.cuts d) (mc : z' ∈ x.cuts d) (A : z'.addr = z.addr) :
    Tips (job.data.lane d) a'.join.t.heap z := by
  obtain ⟨_,_,eq,l,r⟩ := sn.fc.projection.cut _ _ mc
  rw [eq,A] at l r
  refine transport (before a' s m l r) ?_
  intro row lk
  obtain ⟨us,vs,done,eq⟩ := sn.replay.written
  have mi : z.addr ∈ (x.cuts false ++ x.cuts true).map Cut.addr :=
    A ▸ List.mem_map_of_mem (Cut.both mc)
  have same (j : Fin 10) (h : Indexing.DeckField j) :
      DisjointCoreCreate.Incident.Read a'.join.t.heap z.addr j (row j) := by
    rw [eq]
    apply sn.replay.context.cut_field done (.inl mi) (decide_eq_true mi) h
    obtain ⟨u,hit,same⟩ := a'.run.wash.edit.read _ _ lk
    refine ⟨u,hit,?_⟩
    rw [same,ite_eq_right]
    rintro (⟨a,eq,field,_⟩|⟨a,eq,field,_⟩)
    · change (Old.entry a'.join.book a).2.1 = .ptr z.addr at eq
      change j ∈ Finish.Margin.fields (Old.entry a'.join.book a).2.2 at field
      rcases sn.replay.coverage.route a with no|⟨d,v,_,target,tag⟩
      · rw [no] at eq;contradiction
      rw [←A] at eq
      rw [tag,Word.ptr.inj (target.symm.trans eq),
        (sn.replay.context.pins.cut _ (Cut.both mc)).2.2] at field
      have err : ∀ i : Fin 10, DeckField i → i ∉ ([3,4,5,6] : List (Fin 10)) := by unfold DeckField;decide
      exact err j h (by simpa [Finish.Margin.fields,TieBookWrapper.bit] using field)
    have err : ∀ i : Fin 10, DeckField i → i ∉ ([4,5] : List (Fin 10)) := by unfold DeckField;decide
    exact err j h field
  obtain ⟨_,rd,ll⟩ := same 8 (.inr (by decide))
  obtain ⟨_,read,rr⟩ := same 9 (.inr (by decide))
  cases Option.some.inj (rd.symm.trans read)
  exact ⟨_,rd,ll,rr⟩

end OpenGates
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
