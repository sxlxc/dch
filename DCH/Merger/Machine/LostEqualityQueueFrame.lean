module

public import DCH.Merger.Machine.LostEqualityMarkedSites
public import DCH.Merger.Machine.LostEqualityRowTags

/-! Public equality-queue writes preserve the full renewed archive,
all source routing, and every coordinate payload. The separation of
public rows follows from their actual homogeneous and pointer fields. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open CertificateDifference (Row Column addresses)
open scoped Classical

structure EqualityWrites (h k : Storage) (P : Set ℕ) (qs : List Row) : Prop where
  domain : k.keys=h.keys
  frame : ∀i f,i∉addresses qs ∨ (f≠1 ∧ f≠4) → read k i f=read h i f
  rows : ∀r∈qs,r.1∉P ∧ Column h r ∧ RefAt h r.1
  refs : RefsKept h k

variable {h k : Storage} {P : Set ℕ} {qs : List Row}

theorem EqualityWrites.fields (w : EqualityWrites h k P qs) (i) (f : Fin F) (a : f≠1) (b : f≠4) :
    read k i f=read h i f := w.frame i f (.inr ⟨a,b⟩)

theorem EqualityWrites.named (w : EqualityWrites h k P qs) {i u} (ref : read h i 0=some (name u)) : i∉addresses qs := by
  rintro inside
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp inside
  obtain ⟨den,_,num,_⟩ := (w.rows r m).2.1
  rw [ref] at num
  cases u <;> simp [name] at num

theorem EqualityWrites.route (w : EqualityWrites h k P qs) {loc room q} (route : Routing h loc room q) : Routing k loc room q := by
  have away : q.base∉addresses qs := by
    intro hit
    obtain ⟨r,m,eq⟩ := List.mem_map.mp hit
    obtain ⟨v,lk,_,y⟩ := route.payload.2
    have result : read h q.base 1=some (.scalar q.point.2) := by simp [FingerTree.Code.read,lk,y]
    exact (w.rows r m).2.2.no_scalar q.point.2 (eq ▸ result)
  exact ⟨⟨(w.fields _ 0 (by decide) (by decide)).trans route.payload.1,
    base_copy route.payload.2 (fun f _ => w.frame _ f (.inl away))⟩,(w.fields _ 2 (by decide) (by decide)).trans route.backlink,
    (w.fields _ 7 (by decide) (by decide)).trans route.target,w.domain ▸ route.live⟩

theorem EqualityWrites.cell (w : EqualityWrites h k P qs) {row : SiteRow} {tail} (old : row.Stored h tail) : row.Stored k tail := by
  have ends {e : EndRow} (data : e.Stored h) : e.Stored k := by
    obtain ⟨den,pos,num,div⟩ := data.column
    exact ⟨⟨den,pos,(w.fields _ 0 (by decide) (by decide)).trans num,(w.fields _ 7 (by decide) (by decide)).trans div⟩,
      fun d => (w.fields _ _ (by cases d <;> decide) (by cases d <;> decide)).trans (data.shells d)⟩
  refine ⟨(w.frame _ 1 (.inl (w.named old.2.1))).trans old.1,(w.fields _ 0 (by decide) (by decide)).trans old.2.1,?_⟩
  intro a b m
  obtain ⟨ref,l,r⟩ := old.2.2 a b m
  exact ⟨(w.fields _ 2 (by decide) (by decide)).trans ref,ends l,ends r⟩

theorem EqualityWrites.marker {pub key row next} (w : EqualityWrites h k P qs) (st : SiteRow.Stored row h next)
    (mark : Mark h P pub key row) : Mark k P pub key row := by
  refine ⟨mark.sitePrivate,(w.frame _ 4 (.inl (w.named st.2.1))).trans mark.publicId,?_,fun p m => w.refs _ (mark.next p m)⟩
  intro p m
  obtain ⟨off,den,pos,num,div⟩ := mark.crossing p m
  exact ⟨off,den,pos,(w.fields _ 0 (by decide) (by decide)).trans num,(w.fields _ 7 (by decide) (by decide)).trans div⟩

theorem EqualityWrites.archive {S V G} {table : CandidateTable S} {a b : SiteEnd S V G} {ss : Sites table a b}
    {face pub owner root xs D loc room side} (w : EqualityWrites h k P qs)
    (old : MarkedSites h face pub owner ss root xs P D loc room side) (exclusive : ∀p,room p∈P) :
    MarkedSites k face pub owner ss root xs P D loc room side := by
  have stream {vs : List SiteRow} (st : Stream h vs) : Stream k vs := by
    induction vs with | nil => trivial | cons v vs ih => exact ⟨w.cell st.1,ih st.2⟩
  have marks {keys rows} (st : Stream h rows) (ms : Marks h P pub keys rows) : Marks k P pub keys rows := by
    induction ms with | nil => exact .nil | cons m _ ih => exact .cons (w.marker st.1 m) (ih st.2)
  have roomOff (q : Point) : room q∉addresses qs := by
    intro m
    obtain ⟨x,h,e⟩ := List.mem_map.mp m
    exact (w.rows x h).1 (e ▸ exclusive q)
  let r := old.resident
  refine ⟨⟨r.image,⟨r.directory.names.copy_eight (fun i => w.fields i 8 (by decide) (by decide)),
    (w.frame _ 1 (.inl (w.named (u:=none) old.header))).trans r.directory.initial,stream r.directory.links⟩,
    r.unique,?_,?_⟩,(w.fields _ 0 (by decide) (by decide)).trans old.header,marks r.directory.links old.marks⟩
  · intro s m
    obtain ⟨off,paths⟩ := r.data s m
    refine ⟨off,fun a b hit e me pair hp => ?_⟩
    have both := paths a b hit e me pair hp
    exact ⟨w.route both.1,w.route both.2⟩
  · intro p m g
    have fr := w.frame _ (field side g) (.inl (roomOff p))
    exact ⟨fun i used => fr.trans ((r.incidence p m g).1 i used),fun no => fr.trans ((r.incidence p m g).2 no)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
