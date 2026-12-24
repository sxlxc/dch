module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack
import Mathlib.Tactic

/-! Separate the bridge and shortcut facts from subsequent site updates.
The latter can remove obsolete hit entries before installing new sites. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open GuardWindow.Queue (Ticket)
variable {p : Plan} {qs : List Ticket} {rs : List SearchResult} {z : Job}

def Rebuilt (p : Plan) (qs : List Ticket) (rs : List SearchResult) : Prop :=
  ∃ g, WithCuts p qs rs g

theorem Rebuilt.of_joined {H : Heap} (a : Joined p qs rs H) : Rebuilt p qs rs := by
  obtain ⟨g,_,_,w,_⟩ := a.rows
  exact ⟨g,w⟩

theorem Rebuilt.drain (a : Rebuilt p qs rs) :
    ∃ g, Rerouted p.events p.frame g qs rs ∧ p.jobs.length = p.events.length := by
  obtain ⟨_,⟨_,_,⟨_,_,d,b,_⟩,_⟩⟩ := a
  have len {x f zs ps} (w : BoundJobs x f zs ps) : zs.length = ps.length := by
    induction zs generalizing ps with
    | nil => cases ps <;> first | contradiction | rfl
    | cons z zs ih =>
      cases ps with
      | nil => contradiction
      | cons y ys => exact congrArg Nat.succ (ih w.2)
  have n := len b
  rw [List.length_zip,← d.hits.length_eq,min_self] at n
  exact ⟨_,d,n.trans d.len⟩

theorem Rebuilt.ports (a : Rebuilt p qs rs) (m : z ∈ p.jobs) : z.Ports p.x := by
  obtain ⟨_,⟨_,_,⟨_,_,_,jobs,_⟩,_⟩⟩ := a
  suffices ∀ {zs ps}, BoundJobs p.x p.frame zs ps → z ∈ zs → z.Ports p.x from this jobs m
  intro zs ps
  induction zs generalizing ps with
  | nil => simp
  | cons j zs ih =>
    intro l n
    cases ps with
    | nil => contradiction
    | cons q ps =>
      rcases List.mem_cons.mp n with rfl|t
      · exact l.1.ports
      exact ih l.2 t

theorem Rebuilt.sound (a : Rebuilt p qs rs) :
    ∀ᶠ t in levels, ∀ b, (p.band b).Sound t := by
  obtain ⟨_,⟨_,_,_,_,⟨_,_,l,_,r⟩⟩⟩ := a
  filter_upwards [l.sound,r.sound] with t u v
  rintro (_|_)
  · exact u
  exact v

end DCH.Unified.Merger.PhysMergerFinal.Finish
