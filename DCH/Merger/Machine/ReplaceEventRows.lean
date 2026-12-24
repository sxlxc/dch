module

public import DCH.Merger.Machine.ReplaceProtectedRows

/-! Allocation and reuse of event records in the overlapping merger.
The two retired lists enumerate exactly the old public rows to release.
All finite and ray requests write outside those two lists. -/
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

/-- The live addresses at the end of the certificate update. New finite
columns are allocated separately from the old public rows. -/
structure BridgeEntry.EventRows (ent : BridgeEntry post prior v room) (s : Mem) (dir : ℕ)
    (addr : Tagged→ℕ) (born : List Row) : Prop where
  reserved : ∀j,post.publicRow j → j∈s.heap.keys ∧ j≠dir ∧ j∉addresses born ∧ ∀z∈I.eventSet,j≠addr z
  events : ∀z∈I.eventSet,addr z∈s.heap.keys ∧ addr z∉addresses born ∧ ∀x g,room x g≠addr z
  slots : ∀x g,room x g∈s.heap.keys ∧ room x g≠dir

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}

theorem BridgeEntry.EventRows.reservedRows (rows : ent.EventRows s dir addr born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (j) (m : ent.SearchRow j) : j∈s.heap.keys ∧ j≠dir ∧ ∀g z,z∈remaining I (J) p g → j≠addr z := by
  have oldEvent {g z} (mz : z∈remaining I (J) p g) : z∈I.eventSet :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp mz).1).1
  rcases ent.search_cases table private_ m with pub|⟨x,g,rfl⟩
  · obtain ⟨key,off,_,ne⟩ := rows.reserved j pub
    exact ⟨key,off,fun _ z mz => ne z (oldEvent mz)⟩
  · exact ⟨(rows.slots x g).1,(rows.slots x g).2,fun _ z mz => (rows.events z (oldEvent mz)).2.2 x g⟩

theorem BridgeEntry.DirectoryInput.old_event (a : ent.DirectoryInput s dir addr old)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {i e} (m : e∈old i) : directed i.2 e∈I.eventSet :=
  (issued_iff ok gp ex i.2 e).mpr ⟨i.1,(a.correct i).symm.trans (by rw [show old i=some e from m];rfl)⟩

theorem BridgeEntry.DirectoryInput.retired_identity (a : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (ent.scheduledContext old lost) I d p L addr s lost born) :
    let W := ent.scheduledContext old lost
    ∀b∈W.fs++W.bs,b.1=addr b.2 := by
  let base := finiteBase (labelled ((J).side (!d)).toFinset lost)
  have each {b g} (m : b∈retiredLists (J) old base allRays g) : b.1=addr b.2 := by
    rcases mem_retiredLists.mp m with m|⟨i,_,_,e,me,rfl⟩
    · have label : b∈labelled ((J).side (!d)).toFinset lost := by
        cases g
        · exact m
        · simp [base,finiteBase] at m
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp label
      exact support.located r mr
    · exact a.rayId i e (old_lost me).1
  intro W b m
  exact (List.mem_append.mp m).elim (fun h => each (g:=false) h) (fun h => each (g:=true) h)

theorem BridgeEntry.DirectoryInput.retired_addresses (a : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (ent.scheduledContext old lost) I d p L addr s lost born)
    (prep : Prepared (ent.scheduledContext old lost) I (J) p u) :
    let W := ent.scheduledContext old lost
    W.retiredIds.toFinset=(I.eventSet \ (J).eventSet).image addr ∧ W.retiredIds.Nodup := by
  let W := ent.scheduledContext old lost
  let tags := (W.fs++W.bs).map Prod.snd
  have eq : W.retiredIds=tags.map addr := by
    rw [show tags=(W.fs++W.bs).map Prod.snd from rfl,List.map_map]
    exact List.map_congr_left (fun _ m => a.retired_identity support _ m)
  have keys : tags.toFinset=I.eventSet \ (J).eventSet := prep.retired.tags
  have inj : Set.InjOn addr {z | z∈tags} := by
    intro x hx y hy
    have sub {z} (m : z∈tags) : z∈I.eventSet := (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr m)).1
    exact support.unique (sub hx) (sub hy)
  intro _
  change W.retiredIds.toFinset=_ ∧ W.retiredIds.Nodup
  rw [eq,←keys]
  refine ⟨?_,(List.nodup_map_iff_inj_on (show tags.Nodup from prep.retired.once)).mpr inj⟩
  ext j
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]

/-- A scheduled event record comes from a new finite column, one of the
four fresh ray allocations, or a retained public event. -/
def EventOrigin (I K : Inputs) (s : Mem) (addr : Tagged→ℕ) (born : List Row) (j : ℕ) :=
  j∈addresses born ∨ j∉s.heap.keys ∨ ∃z∈I.eventSet,z∈K.eventSet ∧ j=addr z

theorem BridgeEntry.EventRows.away (rows : ent.EventRows s dir addr born) {j}
    (origin : EventOrigin I (J) s addr born j) : ¬post.publicRow j := by
  intro m
  obtain ⟨live,_,fresh,off⟩ := rows.reserved j m
  rcases origin with b|new_|⟨z,hz,_,eq⟩
  · exact fresh b
  · exact new_ live
  · exact off z hz eq

theorem BridgeEntry.EventRows.retired_ne (rows : ent.EventRows s dir addr born)
    (unique : Set.InjOn addr I.eventSet) {j}
    (origin : EventOrigin I (J) s addr born j) {b} (mb : b∈(I.eventSet \ (J).eventSet).image addr) : b≠j := by
  obtain ⟨z,mz,rfl⟩ := Finset.mem_image.mp mb
  obtain ⟨then_,gone⟩ := Finset.mem_sdiff.mp mz
  obtain ⟨live,_,_⟩ := rows.events _ then_
  intro eq
  rcases origin with b|new_|⟨x,hx,nx,id⟩
  · exact (rows.events _ then_).2.1 (eq ▸ b)
  · exact new_ (eq ▸ live)
  · exact gone ((unique then_ hx (eq.trans id)) ▸ nx)

theorem finite_origin {I K : Inputs} {p s addr} {born : List Row} {q : Ticket}
    (m : q.id∈addresses born ∨ ∃g,q.tagged∈remaining I K p g ∧ q.id=addr q.tagged) :
    EventOrigin I K s addr born q.id := by
  rcases m with m|⟨g,k,id⟩
  · exact .inl m
  obtain ⟨a,b⟩ := Finset.mem_inter.mp k
  exact .inr (.inr ⟨_,(Finset.mem_filter.mp a).1,b,id⟩)

theorem BridgeEntry.DirectoryInput.ray_origin (a : ent.DirectoryInput s dir addr old)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (correct : Correct (J) now)
    {i : Ray} {e : RayRow} (me : e∈now i) (m : e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2)) :
    EventOrigin I (J) s addr born e.addr := by
  rcases m with h|⟨g,h⟩
  · exact .inr (.inl h)
  have cur := (issued_iff legal.result gp' ex' i.2 e).mpr ⟨i.1,(correct i).symm.trans (by rw [show now i=some e from me];rfl)⟩
  exact .inr (.inr ⟨directed i.2 e,a.old_event ok gp ex (i:=(g,i.2)) h,cur,a.rayId (g,i.2) _ h⟩)

end DCH.Merger.Physical.PaperReplace
