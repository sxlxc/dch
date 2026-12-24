module

public import DCH.Merger.Machine.ReplaceAddressReuse

/-! The logical address map of the next call is determined by the
existing records. It is a proof of ownership, never a machine lookup.
Every current tag has one public row, disjoint from every other tag. -/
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

structure NextEvents (I K : Inputs) (addr : Tagged→ℕ) (qs : List Ticket) (now : Ray→Option RayRow)
    (dest : Tagged→ℕ) : Prop where
  common : ∀z∈I.eventSet,z∈K.eventSet → dest z=addr z
  finite : ∀q∈qs,q.id=dest q.tagged
  ray : ∀i,∀e∈now i,e.addr=dest (directed i.2 e)
  unique : Set.InjOn dest K.eventSet

private def Selected (I K : Inputs) (addr : Tagged→ℕ) (qs : List Ticket) (now : Ray→Option RayRow)
    (z : Tagged) (j : ℕ) :=
  (z∈I.eventSet ∧ z∈K.eventSet ∧ j=addr z) ∨
  (z∉I.eventSet ∧ ∃q∈qs,q.tagged=z ∧ j=q.id) ∨
  (z∉I.eventSet ∧ ∃i,∃e∈now i,directed i.2 e=z ∧ j=e.addr)

private theorem selected_total {I K addr qs now p W s} (ok : K.Legal) (gp : GeneralPosition K.points) (ex : exclusive K)
    (sc : Scheduled W I K p s qs) (cur : Correct K now) {z} (m : z∈K.eventSet) :
    ∃j,Selected I K addr qs now z j := by
  by_cases old : z∈I.eventSet
  · exact ⟨addr z,.inl ⟨old,m,rfl⟩⟩
  by_cases finite : z.tag=.finite
  · have req : z∈requests I K p := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨m,old⟩)
    obtain ⟨q,mq,eq⟩ := sc.complete z req finite
    exact ⟨q.id,.inr (.inl ⟨old,q,mq,eq,rfl⟩)⟩
  · obtain ⟨i,e,me,eq⟩ := ray_present ok gp ex cur m finite
    exact ⟨e.addr,.inr (.inr ⟨old,i,e,me,eq,rfl⟩)⟩

private theorem selected_single {I K addr qs now p W s} (sc : Scheduled W I K p s qs) (cur : Correct K now)
    {z a b} (left : Selected I K addr qs now z a) (right : Selected I K addr qs now z b) : a=b := by
  rcases left with ⟨m,_,rfl⟩|⟨n,q,mq,f,rfl⟩|⟨n,i,e,me,f,rfl⟩ <;>
    rcases right with ⟨m',_,rfl⟩|⟨n',q',mq',g,rfl⟩|⟨n',i',e',me',g,rfl⟩
  · rfl
  · exact (n' m).elim
  · exact (n' m).elim
  · exact (n m').elim
  · have same := (List.nodup_map_iff_inj_on sc.tags.of_map).mp sc.tags q mq q' mq' (f.trans g.symm)
    exact congrArg Ticket.id same
  · exact (ray_not_finite i'.2 e' (congrArg Tagged.tag (g.trans f.symm))).elim
  · exact (n m').elim
  · exact (ray_not_finite i.2 e (congrArg Tagged.tag (f.trans g.symm))).elim
  · have eq : i=i' := ray_tag_unique cur (z:=z)
      (by rw [show now i=some e from me];exact congrArg some f)
      (by rw [show now i'=some e' from me'];exact congrArg some g)
    subst i'
    have id := Option.some.inj ((show now i=some e from me).symm.trans me')
    exact congrArg RayRow.addr id

variable {s u y : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

private theorem selected_inj (run : arg.Result u qs now)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    {x z j} (left : Selected I (J) addr qs now x j) (right : Selected I (J) addr qs now z j) : x=z := by
  have off (x) (m : x∈I.eventSet) (q) (mq : q∈qs) (fresh : q.tagged∉I.eventSet) : addr x≠q.id := by
    have b := ((run.finite_identity legal.result gp' ex' mq).resolve_left (fun h => fresh h.1)).2
    exact fun eq => (arg.rows.events x m).2.1 (eq ▸ b)
  have far (x) (m : x∈I.eventSet) (i) (e) (me : e∈now i) (fresh : directed i.2 e∉I.eventSet) : addr x≠e.addr := by
    have new_ := ((run.ray_identity ok gp ex me).resolve_left (fun h => fresh h.1)).2
    exact fun eq => new_ (eq ▸ (arg.rows.events x m).1)
  rcases left with ⟨m,_,hx⟩|⟨n,q,mq,rfl,hx⟩|⟨n,i,e,me,rfl,hx⟩ <;>
    rcases right with ⟨m',_,hz⟩|⟨n',q',mq',rfl,hz⟩|⟨n',i',e',me',rfl,hz⟩
  · exact arg.support.unique m m' (hx.symm.trans hz)
  · exact (off x m q' mq' n' (hx.symm.trans hz)).elim
  · exact (far x m i' e' me' n' (hx.symm.trans hz)).elim
  · exact (off z m' q mq n (hz.symm.trans hx)).elim
  · have once : (qs.map Ticket.id).Nodup := run.queue.ids
    exact congrArg Ticket.tagged ((List.nodup_map_iff_inj_on once.of_map).mp once q mq q' mq' (hx.symm.trans hz))
  · exact (run.between.event q mq i' e' me' (hz.symm.trans hx)).elim
  · exact (far z m' i e me n (hz.symm.trans hx)).elim
  · exact (run.between.event q' mq' i e me (hx.symm.trans hz)).elim
  · by_cases same : i=i'
    · subst i'
      exact congrArg (directed i.2) (Option.some.inj ((show now i=some e from me).symm.trans me'))
    · exact (run.rayLayout.separated _ _ same e me e' me' (hx.symm.trans hz)).elim

theorem BridgeEntry.DispatchInput.Result.next_events (run : arg.Result u qs now)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃dest,NextEvents I (J) addr qs now dest := by
  have all_ (z) (m : z∈(J).eventSet) := selected_total (addr:=addr) legal.result gp' ex' run.queue run.current m
  let dest (z : Tagged) := if h : z∈(J).eventSet then (all_ z h).choose else 0
  have chosen (z) (m : z∈(J).eventSet) : Selected I (J) addr qs now z (dest z) := by
    simpa [dest,m] using (all_ z m).choose_spec
  have match_ {z j} (m : z∈(J).eventSet) (h : Selected I (J) addr qs now z j) :=
    selected_single run.queue run.current h (chosen z m)
  have same (z) (m : z∈I.eventSet) (n : z∈(J).eventSet) : dest z=addr z :=
    (match_ n (.inl ⟨m,n,rfl⟩)).symm
  refine ⟨dest,same,?_,?_,?_⟩
  · intro q mq
    have cur := requested_current (run.queue.issued q mq)
    rcases run.finite_identity legal.result gp' ex' mq with ⟨m,id⟩|⟨new_,_⟩
    · exact id.trans (same _ m cur).symm
    · exact match_ cur (.inr (.inl ⟨new_,q,mq,rfl,rfl⟩))
  · intro i e me
    have cur := (issued_iff legal.result gp' ex' i.2 e).mpr ⟨i.1,(run.current i).symm.trans (by rw [show now i=some e from me];rfl)⟩
    rcases run.ray_identity ok gp ex me with ⟨m,id⟩|⟨new_,_⟩
    · exact id.trans (same _ m cur).symm
    · exact match_ cur (.inr (.inr ⟨new_,i,e,me,rfl,rfl⟩))
  · intro x mx z mz eq
    exact selected_inj run ok legal gp gp' ex ex' (chosen _ mx) (eq ▸ chosen _ mz)

end DCH.Merger.Physical.PaperReplace
