module

public import DCH.Unified.Merger.MergerCharges.Full
public import DCH.Unified.Merger.MergerCharges.Space


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands Update PointerMachine HeapFrame
open DCH.JoinDelete.Physical (Directory)
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

/-- Read the actual selected set and forest reserve from the public
representation. This also identifies the initial deposit for priced_create. -/
theorem rep_potential {d : Directory} {dir phi : ℕ} {loc : LocatorTable} {owned : Rows 10}
    (rep : MergerRep d dir I loc phi owned) :
    ∃ reserve, phi = potential I (selectedOrigins I) reserve := by
  obtain ⟨_,_,_,_,_,_,index,_⟩ := rep.parts
  obtain ⟨_,_,_,reserve,_,_,_,_,_,_,rfl,eq⟩ := index.parts
  exact ⟨reserve,eq⟩

/-- A compiled renewal may be priced after the search has returned.
Both selection sets, both coverage constants and all charges can be
chosen using that exact execution. -/
theorem renew_runs_scaled {e : Update.Edit} {q : Query} {pool : Finset Point}
    {w : Renew.Window} {s : Store SymbolicApply.ApplyRegs 10}
    {b : Fin SymbolicBridgeSearch.SearchRegs → Word} {points marks c : Fin 16 → Word}
    {d : Fin SymbolicCreate.CreateRegs → Word} {base : Rows 10}
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (ready : e.Ready pool s) (query : q.Ready pool ⟨b,e.heap s.heap⟩)
    (tapes : Renew.Local points marks c d (e.heap s.heap) w base)
    (patch : e.patch.length ≤ L.length+2) :
    ∃ (v : Store Update.R 10) (r : SearchResult) (vtx mrk u : CertRefine.Mem)
      (t : Renew.Machine) (l k : Rows 10),
      renew.Runs (file s.reg b points marks c d s.heap)
        (Banks.store v.reg (Renew.args vtx.reg mrk.reg u.reg t.reg t.heap).reg t.heap)
        (cost e r w) (s.size+4*w.size) ∧ Found e q s.heap v r ∧ Renew.Installed t w base l k ∧
      ∀ {old new A B : Finset Point} {baseCost per : ℕ} (reserve : ℕ),
        PreservesSelections I J old new →
        Ledger.Charges I J L old new false A →
        Ledger.Charges I J L old new true B →
        w.size + r.departures.length ≤ baseCost * (N) + per * (A.card+B.card) →
        let extra := Update.rate factor * per - unitPrice
        cost e r w + priced extra J new reserve ≤ priced extra I old reserve +
          (Update.rate factor * (1+baseCost) + 81 * (unitPrice+extra)) * (N) := by
  obtain ⟨v,r,vtx,mrk,u,t,l,k,go,found,installed⟩ := Update.renew_runs ready query tapes
  refine ⟨v,r,vtx,mrk,u,t,l,k,go,found,installed,?_⟩
  intro old new A B baseCost per reserve keep left right cover extra
  apply paid_general edit keep left right cover _ (by unfold extra; omega) reserve
  have h := Update.paid factor w legal edit found patch keep
  dsimp only at h
  rw [← Nat.add_assoc (N) w.size]
  exact le_trans (Nat.add_le_add_right (show cost e r w ≤ Update.bill e r w _ from
    Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) _) h

/-- The fixed-price specialization needs no change to the representation.
The remaining 110 ticks per unit are available after pricing the report. -/
theorem full_replace_fixed {A B : Finset Point} {e : Update.Edit} {q : Query}
    {s h} {r : SearchResult} {w : Renew.Window}
    {reserve reserve' trees fee other work k : ℕ}
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (cover : w.size + r.departures.length ≤ k * (N) + (A.card+B.card))
    (found : Found e q h s r) (patch : e.patch.length ≤ L.length+2)
    (split : TreeBill reserve reserve' trees fee)
    (rest : other + fee ≤ 110 * ((N) + (w.size + r.departures.length)))
    (clock : work ≤ other + Update.cost e r w + (38*(I.report J).length+23) + trees) :
    work + potential J new reserve' ≤ potential I old reserve + (82+k)*unitPrice*(N) := by
  have le : totalRate 110 ≤ unitPrice := by
    unfold totalRate
    rw [Nat.add_assoc]
    exact (allowance _).property
  have enough : totalRate 110 * 1 ≤ unitPrice + 0 := by simpa using le
  have h := full_replace_potential_bound legal edit keep left right
    (k:=k) (m:=1) (w:=w) (r:=r) (by simpa only [Nat.one_mul] using cover)
    found patch split rest clock enough rfl rfl
  rw [priced_zero,priced_zero] at h
  apply h.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have bound := Nat.mul_le_mul_right (1+k) le
  rw [replaceRate,Nat.add_zero,Nat.add_mul 82,Nat.mul_comm k]
  rw [Nat.mul_add unitPrice,Nat.mul_one] at bound
  omega

end DCH.Unified.Merger.MergerCharges
