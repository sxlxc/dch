module

public import DCH.Merger.Machine.ReplaceLivePartners

/-! Identity of scheduled events. For a finite ticket the scalar
coordinate in its public row determines the finite tag. For a ray it is
the point together with its direction that determines reuse. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u y : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

theorem BridgeEntry.DispatchInput.Result.born_column (run : arg.Result u qs now)
    {r} (m : r∈born) : Column u.heap r := by
  have col := arg.support.stream.column m
  have off := Column.ne_directory col arg.archive.cache
  obtain ⟨b,pos,num,den⟩ := col
  have live := Retained.read_live num
  exact ⟨b,pos,(run.frame _ live 0 (.inl off) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans num,
    (run.frame _ live 7 (.inl off) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans den⟩

theorem BridgeEntry.DispatchInput.Result.birth_tag (run : arg.Result u qs now)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {q r} (m : q∈qs) (mr : r∈born) (id : q.id=r.1) :
    q.tagged=atColumn ((J).side (!d)).toFinset r.2 ∧ q.tagged∉I.eventSet := by
  let z := atColumn ((J).side (!d)).toFinset r.2
  have new_ : z∈finiteTags (J) \ finiteTags I := by
    rw [←arg.delta.freshLabels]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd)
      (List.mem_map_of_mem (f:=fun x : Row => (x.1,atColumn ((J).side (!d)).toFinset x.2)) mr))
  obtain ⟨now_,gone⟩ := Finset.mem_sdiff.mp new_
  have seen := Finset.mem_filter.mp now_
  have col : q.x=r.2 := (run.queue.valid q m).column.unique (run.born_column mr) id
  have tag : q.tagged=z := ((run.queue.valid q m).tag_column (run.prep.scene.points false)).trans
    ((congrArg (atColumn ((J).side false).toFinset) col).trans (SupportSeek.at_column ok gp ex seen.1 seen.2))
  exact ⟨tag,fun h => gone (Finset.mem_filter.mpr ⟨tag ▸ h,seen.2⟩)⟩

theorem BridgeEntry.DispatchInput.Result.finite_identity (run : arg.Result u qs now)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (ex : exclusive (J)) {q} (m : q∈qs) :
    (q.tagged∈I.eventSet ∧ q.id=addr q.tagged) ∨ (q.tagged∉I.eventSet ∧ q.id∈addresses born) := by
  rcases run.finite q m with b|⟨g,k,id⟩
  · obtain ⟨r,mr,eq⟩ := List.mem_map.mp b
    exact .inr ⟨(run.birth_tag ok gp ex m mr eq.symm).2,b⟩
  · exact .inl ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp k).1).1,id⟩

theorem BridgeEntry.DispatchInput.Result.ray_identity (run : arg.Result u qs now)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {i : Ray} {e : RayRow} (me : e∈now i) :
    (directed i.2 e∈I.eventSet ∧ e.addr=addr (directed i.2 e)) ∨
    (directed i.2 e∉I.eventSet ∧ e.addr∉s.heap.keys) := by
  by_cases was_ : directed i.2 e∈I.eventSet
  · have hit := (choose_old ok gp ex old arg.archive.correct i.2 e).mpr was_
    obtain ⟨r,mr⟩ := Option.isSome_iff_exists.mp hit
    have id := (run.requests_ i).retained e me r mr
    subst r
    rcases (choose_member mr).2 with a|b
    · exact .inl ⟨was_,arg.archive.rayId (false,i.2) e a⟩
    · exact .inl ⟨was_,arg.archive.rayId (true,i.2) e b⟩
  · rcases run.ray i e me with new_|⟨g,k⟩
    · exact .inr ⟨was_,new_⟩
    · exact (was_ (arg.archive.old_event ok gp ex (i:=(g,i.2)) k)).elim

theorem ticket_from_birth {I K : Inputs} {p} {z : Tagged}
    (new_ : z∈finiteTags K \ finiteTags I) : z∈requests I K p := by
  obtain ⟨in_,out⟩ := Finset.mem_sdiff.mp new_
  obtain ⟨seen,tag⟩ := Finset.mem_filter.mp in_
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨seen,fun old => out (Finset.mem_filter.mpr ⟨old,tag⟩)⟩)

theorem ray_present {K : Inputs} {now : Ray→Option RayRow}
    (ok : K.Legal) (gp : GeneralPosition K.points) (dis : exclusive K) (correct : Correct K now)
    {z} (m : z∈K.eventSet) (ray : z.tag≠.finite) :
    ∃i,∃e∈now i,directed i.2 e=z := by
  rcases ((eventSet_spec ok gp dis).1 z).mp m with ⟨tag,_,_⟩|⟨f,tag,shape⟩
  · exact (ray tag).elim
  have chosen : ∃g,issued K g f=some z :=
    shape.elim (fun a => ⟨false,sideHit_spec.mpr ⟨tag,a⟩⟩) (fun b => ⟨true,sideHit_spec.mpr ⟨tag,b⟩⟩)
  obtain ⟨g,h⟩ := chosen
  exact ⟨(g,f),Option.mem_map.mp ((correct (g,f)).trans h)⟩

end DCH.Merger.Physical.PaperReplace
