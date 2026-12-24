module

public import DCH.Merger.Machine.LostEqualityFeed
public import DCH.Merger.Machine.LostEqualityEraseSites

/-! The null first field of each private guard excludes source
shells, coordinate payloads and homogeneous crossing columns.
The owner stamp in field eight and the public locator's field
seven are preserved regardless of the value of that first field. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column)
open scoped Classical

variable {s t : Mem} {ids : List ℕ} {P : Set ℕ} {pub : Point→EndRow} {loc room : Point→ℕ}

def Idle (h : Storage) (ids : List ℕ) := ∀i∈ids,read h i 0=some .nil

theorem FeedFrame.idle (f : FeedFrame s t ids) (idle : Idle s.heap ids) : Idle t.heap ids :=
  fun i m => (f.2.1 _ _ (.inr (by decide))).trans (idle i m)

theorem FeedFrame.column (f : FeedFrame s t ids) {r} (c : Column s.heap r) : Column t.heap r := by
  obtain ⟨d,pos,num,div⟩ := c
  exact ⟨d,pos,(f.2.1 _ _ (.inr (by decide))).trans num,(f.2.1 _ _ (.inr (by decide))).trans div⟩

theorem Idle.off {h : Storage} (idle : Idle h ids) {i w} (hw : read h i 0=some w) (ne : w≠.nil) :
    i∉ids := fun m => ne (Option.some.inj (hw.symm.trans (idle i m)))

theorem Idle.column {h : Storage} (idle : Idle h ids) {r} (c : Column h r) : r.1∉ids := by
  obtain ⟨_,_,num,_⟩ := c
  exact idle.off num (by intro eq;cases eq)

theorem FeedFrame.face (f : FeedFrame s t ids) (idle : Idle s.heap ids)
    {e : EndRow} (old : e.Stored s.heap) : e.Stored t.heap :=
  ⟨f.column old.column,fun g => (f.2.1 _ _ (.inl (idle.column old.column))).trans (old.shells g)⟩

theorem FeedFrame.route (f : FeedFrame s t ids) (idle : Idle s.heap ids) {q}
    (r : Routing s.heap loc room q) : Routing t.heap loc room q := by
  have shell : q.addr∉ids := idle.off r.payload.1 (by intro eq;cases eq)
  have base : q.base∉ids := by
    obtain ⟨row,lk,x,_⟩ := r.payload.2
    have rd : read s.heap q.base 0=some (.scalar q.point.1) := by simp [FingerTree.Code.read,lk,x]
    exact idle.off rd (by intro eq;cases eq)
  exact ⟨⟨(f.2.1 _ _ (.inl shell)).trans r.payload.1,base_copy r.payload.2
    (fun i _ => f.2.1 _ _ (.inl base))⟩,(f.2.1 _ _ (.inl shell)).trans r.backlink,
    (f.2.1 _ _ (.inr (by decide))).trans r.target,f.1 ▸ r.live⟩

theorem FeedFrame.draft (f : FeedFrame s t ids) (idle : Idle s.heap ids) {d : Draft}
    (data : Draft.Ready s.heap P pub d) : Draft.Ready t.heap P pub d := by
  refine ⟨fun a b eq => ⟨f.face idle (data.faces a b eq).1,f.face idle (data.faces a b eq).2⟩,
    fun q m => ⟨(data.public_ q m).1,f.column (data.public_ q m).2⟩,?_⟩
  exact fun q m => (data.refs _ m).copy (f.2.1 _ _ (.inl (idle.column (data.public_ q m).2)))

theorem FeedFrame.site_stream (f : FeedFrame s t ids) (idle : Idle s.heap ids)
    {xs : List SiteRow} (st : Stream s.heap xs) (off : ∀v∈xs,v.addr∉ids) : Stream t.heap xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    have rd (i) := f.2.1 _ i (.inl (off v List.mem_cons_self))
    refine ⟨⟨(rd _).trans st.1.1,(rd _).trans st.1.2.1,?_⟩,ih st.2 (fun q m => off q (.tail _ m))⟩
    intro a b eq
    obtain ⟨link,l,r⟩ := st.1.2.2 a b eq
    exact ⟨(rd _).trans link,f.face idle l,f.face idle r⟩

theorem FeedFrame.markers (f : FeedFrame s t ids) (idle : Idle s.heap ids)
    {xs ks} (ms : Marks s.heap P pub ks xs) (off : ∀v∈xs,v.addr∉ids) : Marks t.heap P pub ks xs := by
  induction ms with
  | nil => exact .nil
  | cons mark _ ih =>
    exact .cons ⟨mark.sitePrivate,(f.2.1 _ _ (.inl (off _ List.mem_cons_self))).trans mark.publicId,
      fun q m => ⟨(mark.crossing q m).1,f.column (mark.crossing q m).2⟩,
      fun q m => (mark.next q m).copy (f.2.1 _ _ (.inl (idle.column (mark.crossing q m).2)))⟩
      (ih (fun z m => off _ (.tail _ m)))

theorem FeedFrame.archive (f : FeedFrame s t ids) (idle : Idle s.heap ids)
    {S V G} {table : CandidateTable S} {a b : SiteEnd S V G}
    {ss : Sites table a b} {ends owner first xs D side}
    (stored : MarkedSites s.heap ends pub owner ss first xs P D loc room side)
    (head_ : first∉ids) (off : ∀v∈xs,v.addr∉ids) (spare : ∀q,room q∉ids) :
    MarkedSites t.heap ends pub owner ss first xs P D loc room side := by
  have same (i) := f.2.1 first i (.inl head_)
  have r := stored.resident
  refine ⟨⟨r.image,⟨r.directory.names.copy_eight (fun i => f.2.1 _ _ (.inr (by decide))),
    (same _).trans r.directory.initial,f.site_stream idle r.directory.links off⟩,
    r.unique,?_,?_⟩,(same _).trans stored.header,f.markers idle stored.marks off⟩
  · intro v m
    refine ⟨(r.data _ m).1,?_⟩
    intro a b eq i mi pair mp
    obtain ⟨l,r⟩ := (r.data _ m).2 a b eq i mi pair mp
    exact ⟨f.route idle l,f.route idle r⟩
  · intro q mq g
    have prev := r.incidence q mq g
    have eq := f.2.1 _ (field side g) (.inl (spare q))
    exact ⟨fun j m => eq.trans (prev.1 _ m),fun no => eq.trans (prev.2 no)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
