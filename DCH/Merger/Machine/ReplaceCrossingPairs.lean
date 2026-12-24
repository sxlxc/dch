module

public import DCH.Merger.Machine.ReplaceArcState

/-! For every finite ticket and each scheduled vertical ray, both
endpoint records are valid at the end of the pass. Facing pointers
come from the same proposal or ray bracket used by the machine. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical


variable {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point} {W : Context} {h k : Storage}
local notation "K" => I.replace d p L

theorem ArcState.crossing (v : ArcState I (K) W h)
    (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post)
    (gp : GeneralPosition (K).points) (layout : ArcLayout (K) W)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    {g a b hit j z rev} (req : z∈requests I (K) p)
    (write : CrossingRoute.Updated (K) h k W.loc W.room j z (RequestQueue.partner (K) z) g a b hit rev W.xs)
    (test : hit=true ↔ activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) z)
    (a₀ : a∈W.xs g) (b₀ : b∈W.xs (!g)) (avoid : ∀q f,W.room q f≠j) :
    ArcPass I (K) W h k ∧ ResidentPair (K) W.xs W.room k (RequestQueue.partner (K) z) := by
  have ass := RequestQueue.partner_spec legal.result gp layout.exclusive_ (requested_current req)
  refine v.bind layout ⟨ass.1,ass.2.2⟩ write ?_ a₀ b₀ avoid
  intro skip
  rw [lg,rg] at test
  exact outside_edge legal gone cut layout.exclusive_ ass (fun yes => Bool.noConfusion (skip.symm.trans (test.mpr yes)))

theorem finite_pairs {qs jobs source}
    (history : History W (K) h k qs jobs)
    (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post)
    (gp : GeneralPosition (K).points) (layout : ArcLayout (K) W)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (req : ∀q∈qs,q.tagged∈requests I (K) p) (valid : ∀q∈qs,TicketAt W (K) q source)
    (v : ArcState I (K) W h) :
    ArcPass I (K) W h k ∧ ∀q∈qs,ResidentPair (K) W.xs W.room k (RequestQueue.partner (K) q.tagged) := by
  induction history with
  | nil => exact ⟨v.skip,by simp⟩
  | @cons h k t q job qs os test write move rest ih =>
    have ticket := valid q List.mem_cons_self
    have face (g) : CrossingRoute.first q.proposal g∈W.xs g ∧ CrossingRoute.last q.proposal g∈W.xs (!g) := by
      cases g
      · exact ⟨ticket.source.left.members.1,ticket.source.right.members.2⟩
      · exact ⟨ticket.source.right.members.1,ticket.source.left.members.2⟩
    have event := req q List.mem_cons_self
    obtain ⟨pass,pair⟩ := v.crossing legal gone cut gp layout lg rg event write test
      (face _).1 (face _).2 ticket.private_
    obtain ⟨later,all_⟩ := ih (fun b m => req b (.tail _ m)) (fun b m => valid b (.tail _ m)) pass.state
    refine ⟨pass.thenPass later,?_⟩
    intro a ma
    rcases List.mem_cons.mp ma with rfl|m
    · have ass := RequestQueue.partner_spec legal.result gp layout.exclusive_ (requested_current event)
      exact later.keep _ ⟨ass.1,ass.2.2⟩ pair
    · exact all_ a m

theorem ray_faces {src : Bool→List Cell} {g left : Bool} {a b tip : Cell}
    (end_ : tipOf (src (!g)) left=some tip) (hit : found (src g) tip=some (a,b)) :
    RayScan.first a tip left∈src (RayScan.direction g left) ∧
    RayScan.last b tip left∈src (!(RayScan.direction g left)) := by
  have edge := (bracket_sound _ _ (Option.filter_eq_some_iff.mp hit).1).1.members
  cases left
  · simp only [RayScan.first,RayScan.last,RayScan.direction,Bool.false_eq_true,ite_false,Bool.not_not]
    exact ⟨List.mem_of_getLast? end_,edge.2⟩
  · exact ⟨edge.1,List.mem_of_head? end_⟩

theorem ray_pairs {is jobs now dir}
    (history : Results W I (K) p now h k is jobs)
    (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post)
    (gp : GeneralPosition (K).points) (layout : ArcLayout (K) W)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (rows : RayScan.Layout W I (K) dir now) (v : ArcState I (K) W h) :
    ArcPass I (K) W h k ∧ ∀i∈is,∀a∈scheduledRow I (K) p i now,
      ResidentPair (K) W.xs W.room k (RequestQueue.partner (K) (directed i.2 a)) := by
  induction history with
  | nil => exact ⟨v.skip,by simp⟩
  | @cons h k t i job is os result rest ih =>
    cases sel : scheduledRow I (K) p i now with
    | none =>
      rw [RayScan.Result,sel] at result
      obtain ⟨rfl,rfl⟩ := result
      obtain ⟨last_,all_⟩ := ih v
      refine ⟨last_,?_⟩
      intro j mj a ma
      rcases List.mem_cons.mp mj with rfl|later
      · simp [sel] at ma
      · exact all_ j later a ma
    | some r =>
      rw [RayScan.Result,sel] at result
      obtain ⟨a,b,tip,end_,hit,_,test,write,_⟩ := result
      have chosen := Option.filter_eq_some_iff.mp sel
      have req : directed i.2 r∈requests I (K) p := of_decide_eq_true chosen.2
      obtain ⟨lo,hi⟩ := ray_faces (src:=W.xs) (g:=i.1) end_ hit
      obtain ⟨pass,pair⟩ := v.crossing legal gone cut gp layout lg rg req write test lo hi (rows.private_ i r chosen.1)
      obtain ⟨last_,all_⟩ := ih pass.state
      refine ⟨pass.thenPass last_,?_⟩
      intro j mj y my
      rcases List.mem_cons.mp mj with rfl|later
      · have eq := Option.some.inj (sel.symm.trans my)
        subst y
        have ass := RequestQueue.partner_spec legal.result gp layout.exclusive_ (requested_current req)
        exact last_.keep _ ⟨ass.1,ass.2.2⟩ pair
      · exact all_ j later y my

end DCH.Merger.Physical.PaperReplace
