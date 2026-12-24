module

public import DCH.Merger.Machine.ReplaceBatchSearch

/-! Source records and the detached pivot remain readable through all
three bridge dispatches. The event labels, private slots and public
predecessor are the only fields a bridge publication may change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay RayScan Capture
open FiniteQueue (Ticket)
open scoped Classical

theorem ray_frame {W I J p now h k is jobs} (results : Results W I J p now h k is jobs)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) :
    k.keys=h.keys ∧ ∀j f,(∀i∈is,∀r∈now i,Outside W J r.addr j f) → read k j f=read h j f := by
  induction results with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | @cons h k t i job is os result rest ih =>
    cases sel : scheduledRow I J p i now with
    | none =>
      rw [RayScan.Result,sel] at result
      obtain ⟨rfl,rfl⟩ := result
      exact ⟨ih.1,fun j f safe => ih.2 _ _ (fun n m => safe n (.tail _ m))⟩
    | some r =>
      rw [RayScan.Result,sel] at result
      obtain ⟨_,_,_,_,_,_,_,write,_⟩ := result
      have chosen := Option.filter_eq_some_iff.mp sel
      have req : directed i.2 r∈requests I J p := of_decide_eq_true chosen.2
      have ass := RequestQueue.partner_spec ok gp ex (requested_current req)
      exact ⟨ih.1.trans write.frame.1,fun j f safe => (ih.2 j f (fun n m => safe n (.tail _ m))).trans
        (write.frame.2 _ _ ((safe i List.mem_cons_self r chosen.1).safe ass _))⟩

theorem batch_frame {W I J p now h h₁ h₂ h₃ qs fs rs post gap} (fin : History W J h h₁ qs fs)
    (ray : Results W I J p now h₁ h₂ allRays rs) (last : GapResult W I J post h₂ h₃ gap)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) (tags : ∀q∈qs,q.tagged∈J.eventSet)
    (j : ℕ) (f : Fin 9) (events : (∀q∈qs,j≠q.id) ∧ (∀i,∀r∈now i,j≠r.addr) ∨ f≠2 ∧ f≠3)
    (rooms : (∀q∈upperVertices J.points,∀g,j≠W.room q g) ∨ f≠0 ∧ f≠1 ∧ f≠2)
    (handle : (∀q∈upperVertices J.points,j≠W.loc q) ∨ f≠5) :
    read h₃ j f=read h j f := by
  have protect (a) (ok_ : j≠a ∨ f≠2 ∧ f≠3) : Outside W J a j f :=
    ⟨ok_,rooms.elim Or.inr (fun hf => .inl (by simp [hf])),handle.symm⟩
  have f0 := (fin.frame ok gp ex tags).2 j f (fun q mq => protect _ (events.imp (fun pr => pr.1 q mq) id))
  have f1 := (ray_frame ray ok gp ex).2 j f (fun i _ r mr => protect _ (events.imp (fun pr => pr.2 i r mr) id))
  exact ((gap_frame last).2 j f (fun e m => ⟨rooms.imp (fun v => ⟨v _ m.1.1 true,v _ m.1.2.1 false⟩) id,
    handle.imp (fun v => v _ m.1.2.1) id⟩)).trans (f1.trans f0)

end DCH.Merger.Physical.BridgeCode.RepairBatch

namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan
open scoped Classical

variable {was : Storage} {t v u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L
local notation "active" => activeRows dir l r (post.chain false) (post.chain true) post.loc

theorem BridgeEntry.batch_fields (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (dis : exclusive J) {W : Context} (rooms : W.room=room)
    {start h₁ h₂ h₃ : Storage} {qs fs rs now job}
    (fin : History W (J) start h₁ qs fs) (ray : Results W I (J) p now h₁ h₂ allRays rs)
    (last : GapResult W I (J) post.guards.right h₂ h₃ job) (tags : ∀q∈qs,q.tagged∈(J).eventSet)
    (tickets : ∀q∈qs,q.id∉active) (rays : ∀i,∀r∈now i,r.addr∉active)
    (carried : ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read start i f=read v.heap i f)
    (reclaimed : u.heap=eraseAll h₃ (bankIds post.bank)) :
    ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read u.heap i f=read t.heap i f := by
  intro i mi f five seven
  have stay := batch_frame fin ray last legal.result gp dis tags i f
    (.inl ⟨fun q m eq => tickets q m (eq ▸ mi),fun n r mr eq => rays n r mr (eq ▸ mi)⟩)
    (.inl (fun q m g eq => ent.private_ q (post.coord_of_vertex m) g (rooms ▸ eq ▸ mi))) (.inr five)
  have freed : read u.heap i f=read h₃ i f := by simp [reclaimed,FingerTree.Code.read,eraseAll_lookup,post.bank_away old i mi]
  exact freed.trans (stay.trans ((carried i mi f five seven).trans (ent.active i mi f seven)))

end DCH.Merger.Physical.PaperReplace
