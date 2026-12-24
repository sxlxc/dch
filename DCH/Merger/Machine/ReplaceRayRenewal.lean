module

public import DCH.Merger.Machine.ReplaceFiniteRenewal

/-! The four ray visits leave current partner pairs on all occupied
rows. An unscheduled ray keeps its certified pair even if it moved
to the opposite source's directory slot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

theorem ray_partners {W : Context} {I K p now h k is jobs dir} (results : Results W I K p now h k is jobs)
    (ok : K.Legal) (gp : GeneralPosition K.points) (ex : exclusive K)
    (layout : RayScan.Layout W I K dir now) (i) (e) (me : e∈now i)
    (start : (i∈is ∧ directed i.2 e∈requests I K p) ∨
      NativePartners.Linked h W.loc K.left.toFinset K.right.toFinset i.2 e.addr (directed i.2 e)) :
    NativePartners.Linked k W.loc K.left.toFinset K.right.toFinset i.2 e.addr (directed i.2 e) := by
  induction results with
  | nil => exact start.resolve_left (by simp)
  | @cons h k t j job js os result rest ih =>
    apply ih
    cases sel : scheduledRow I K p j now with
    | none =>
      rw [RayScan.Result,sel] at result
      rw [result.1]
      rcases start with ⟨mem,req⟩|keep
      · rcases List.mem_cons.mp mem with rfl|later
        · simp [scheduledRow,show now i=some e from me,req] at sel
        · exact .inl ⟨later,req⟩
      · exact .inr keep
    | some a =>
      rw [RayScan.Result,sel] at result
      obtain ⟨_,_,_,_,_,_,_,write,_⟩ := result
      have chosen := Option.filter_eq_some_iff.mp sel
      by_cases eq : i=j
      · subst j
        have same := Option.some.inj ((show now i=some e from me).symm.trans chosen.1)
        subst a
        exact .inr write.linked
      rcases start with ⟨mem,req⟩|keep
      · exact .inl ⟨(List.mem_cons.mp mem).resolve_left eq,req⟩
      have req : directed j.2 a∈requests I K p := of_decide_eq_true chosen.2
      have ass := RequestQueue.partner_spec ok gp ex (requested_current req)
      refine .inr (transfer_linked keep ?_)
      intro f hf
      have safe : Outside W K a.addr e.addr f := ⟨.inl (layout.separated i j eq e me a chosen.1),
        .inr (fun x _ g => Ne.symm (layout.private_ _ _ me x g)),.inl (by rcases hf with rfl|rfl <;> decide)⟩
      exact write.frame.2 _ _ (safe.safe ass _)

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc
variable {h : Storage}
  {returned : published.Returned h}
local notation "curr" => (fun g => post.chain g)

theorem BridgeEntry.DispatchInput.Result.ray_current (run : arg.Result u qs now)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (ex : exclusive (J)) {i e} (me : e∈now i) :
    directed i.2 e∈(J).eventSet :=
  (issued_iff ok gp ex i.2 e).mpr ⟨i.1,(run.current i).symm.trans (by rw [show now i=some e from me];rfl)⟩

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.ray_kept
    (_ret : published.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (i) (e) (me : e∈now i) : run.Kept e.addr := by
  rw [published.next.ray i e me]
  exact published.event_kept ok legal gp gp' ex ex' layout _ (run.ray_current legal.result gp' ex' me)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.ray_partner
    (ret : published.Returned h) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (i) (e) (me : e∈now i) :
    NativePartners.Linked h post.loc (J).left.toFinset (J).right.toFinset i.2 e.addr (directed i.2 e) := by
  obtain ⟨h₁,h₂,h₃,_,_,_,fin,ray,last,final⟩ := done_.history
  have kept := ret.ray_kept ok legal gp gp' ex ex' layout i e me
  have pair : NativePartners.Linked h₂ post.loc (J).left.toFinset (J).right.toFinset i.2 e.addr (directed i.2 e) := by
    apply ray_partners ray legal.result gp' ex' run.rayLayout i e me
    by_cases req : directed i.2 e∈requests I (J) p
    · exact .inl ⟨(by rcases i with ⟨a,b⟩; cases a <;> cases b <;> decide),req⟩
    have mx := run.ray_current legal.result gp' ex' me
    have earlier : directed i.2 e∈I.eventSet := by
      by_contra ne
      exact req (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mx,ne⟩))
    have atEntry := still_linked ok legal gp gp' ex ex' mx req ((run.requests_ i).linked e me earlier)
    refine .inr (transfer_linked atEntry ?_)
    intro f hf
    apply (fin.frame legal.result gp' ex' (fun q m => requested_current (run.queue.issued q m))).2
    intro q m
    exact ⟨.inl (run.between.event q m i e me),.inr (fun q _ g => Ne.symm (kept.slots q g)),
      .inl (by rcases hf with rfl|rfl <;> decide)⟩
  apply transfer_linked pair
  intro f hf
  have nf : f≠5 := by rcases hf with rfl|rfl <;> decide
  have gap := (gap_frame last).2 e.addr f (fun a _ =>
    ⟨.inl ⟨Ne.symm (kept.slots a.1 true),Ne.symm (kept.slots a.2 false)⟩,.inr nf⟩)
  exact (ret.copy_private legal gone kept f).trans (Eq.trans (b:=read h₃ e.addr f)
    (by simp [final,FingerTree.Code.read,eraseAll_lookup,kept.kept]) gap)

end DCH.Merger.Physical.PaperReplace
