module

public import DCH.Unified.Merger.GuardWindow.Cover
public import DCH.Unified.Merger.GuardWindow.PhaseOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)
local notation "S" => List.toFinset (Inputs.side I (!side))
local notation "V" => List.toFinset (Inputs.side I side)
local notation "T" => List.toFinset (Inputs.side J side)

open SymbolicBridgeSearch

/-- The accounting interface only observes the two contact ports.
Project these from the pointer search. No index is stored in a register. -/
theorem account_contact {h : Rows 10} {e : Update.Edit} {q : Queue.Ticket} {r : SearchResult}
    (geom : ∀ᶠ z in levels, Update.Applied e h (e.heap h) z) (hit : Queue.Sound q r) :
    ∃ v, Update.Found e q.query h v r := by
  obtain ⟨u,found⟩ := hit
  let regs := Function.update (Function.update (fun _ : Fin SearchRegs => Word.nil)
    srU (u.reg PointerBridgeSearch.rU)) srV (u.reg PointerBridgeSearch.rV)
  refine ⟨Banks.store (fun _ => .nil) regs (e.heap h),rfl,found.loop,?_,?_,
    found.once,found.tests,geom.and found.geometry⟩
  · rw [Banks.right_reg]
    exact (Function.update_of_ne (by decide : srU ≠ srV) ..).trans
      ((Function.update_self ..).trans found.left)
  rw [Banks.right_reg];exact (Function.update_self ..).trans found.right

/-- A matched ticket can also be used with the single-search archive
bound. The explicit remainder includes the other polarity and searches. -/
theorem full {k f c o reserve post trees fee : ℕ} {e : Update.Edit} {h : Rows 10}
    {q : Queue.Ticket} {r : SearchResult} (legal : I.Legal) (edit : LegalReplace I side p L)
    (data : Match x old new k f) (hits : List.Forall₂ Queue.Sound x.batch.qs rs)
    (events : x.batch.qs.length ≤ 2*L.length+12)
    (ticket : (q,r) ∈ x.batch.qs.zip rs) (classified : SearchMatch I J L old new r c)
    (geom : ∀ᶠ z in levels, Update.Applied e h (e.heap h) z)
    (patch : e.patch.length ≤ L.length+2) (tree : TreeBill reserve post trees fee)
    (other : x.retired+fee+unit*(x.b.w.size+
      ((Queue.departures x.batch.qs rs).length-r.departures.length)) ≤
      o*((N)+(x.a.w.size+r.departures.length))) :
    let extra := surcharge (unit+o) (2*chargeCost k)
    x.price rs + trees + priced extra J new post ≤ priced extra I old reserve +
      replaceRate (unit+o) (coverCost k f c) extra*(N) := by
  obtain ⟨⟨a,b,u,limit,energy,entryFee,passes,entry,locality,prev,next,left,_⟩⟩ := data
  obtain ⟨A,B,l,rgt,_,keep,size⟩ :=
    charges_of_reestablish legal edit passes entry locality prev next left classified
  have sound : Queue.Sound q r := by
    suffices ∀ pair ∈ x.batch.qs.zip rs, Queue.Sound pair.1 pair.2 from this _ ticket
    clear ticket other
    generalize x.batch.qs = qs at hits ⊢
    induction hits with
    | nil => simp
    | cons hit _ ih =>
      intro pair m
      rcases List.mem_cons.mp m with rfl|tail
      · exact hit
      exact ih pair tail
  obtain ⟨v,found⟩ := account_contact geom sound
  have bill := ticks hits events
  have fixed : x.price rs + fee ≤ (unit+o)*((N)+(x.a.w.size+r.departures.length)) := by
    have le := Nat.mul_le_mul_left unit (show (N)+x.volume rs ≤
        (N)+(x.a.w.size+r.departures.length) +
        (x.b.w.size+((Queue.departures x.batch.qs rs).length-r.departures.length)) by
      unfold volume;omega)
    conv_rhs at le => rw [Nat.mul_add]
    rw [Nat.add_mul];omega
  intro extra
  exact full_replace_potential_bound legal edit keep l rgt size found patch tree fixed
    (by omega) (extra:=extra) (by unfold extra surcharge;omega) rfl rfl

end Window

end DCH.Unified.Merger.GuardWindow
