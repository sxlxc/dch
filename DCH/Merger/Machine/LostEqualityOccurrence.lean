module

public import DCH.Merger.ReestablishLocalCrossings
public import DCH.Merger.Machine.LostEqualityEmit
public import DCH.Merger.Machine.LostEqualityArchiveCall

/-! Field four of a site records its public equality occurrence.
It contains the public equality address when the incoming guard is a
crossing and null when that guard is a selected point. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open scoped Classical
abbrev SiteKey := Point ⊕ Point

def crossingWord (endAt : Point→EndRow) (k : SiteKey) :=
  name ((crossingOf k).map (fun p => (endAt p).addr))

structure Mark (h : Storage) (P : Set ℕ) (endAt : Point→EndRow) (key : SiteKey) (row : SiteRow) : Prop where
  sitePrivate : row.addr∉P
  publicId : read h row.addr 4=some (crossingWord endAt key)
  crossing : ∀p∈crossingOf key,(endAt p).addr∉P ∧ CertificateDifference.Column h ((endAt p).addr,(endAt p).column)

  next : ∀p∈crossingOf key,RefAt h (endAt p).addr

abbrev Marks (h : Storage) (P : Set ℕ) (endAt : Point→EndRow) (keys : List SiteKey) (xs : List SiteRow) :=
  List.Forall₂ (Mark h P endAt) keys xs

theorem Mark.allocated {h k : Storage} {ids} (al : Allocated h k ids) {P endAt key row} (mark : Mark h P endAt key row) : Mark k P endAt key row :=
by
  refine ⟨mark.sitePrivate,allocated_read al mark.publicId,?_,fun p m => let ⟨q,rd⟩ := mark.next p m; ⟨q,allocated_read al rd⟩⟩
  intro p m
  obtain ⟨free,d,pos,num,den⟩ := mark.crossing p m
  exact ⟨free,d,pos,allocated_read al num,allocated_read al den⟩

theorem Marks.allocated {h k : Storage} {ids} (al : Allocated h k ids) {P endAt ks xs} (r : Marks h P endAt ks xs) : Marks k P endAt ks xs := by
  induction r with
  | nil => exact .nil
  | cons m _ ih => exact .cons (m.allocated al) ih

theorem Mark.kept {h k : Storage} {P endAt key row} (mark : Mark h P endAt key row)
    (keep : ∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → f≠1 → f≠8 → read k i f=read h i f) (refs : RefsKept h k) :
    Mark k P endAt key row := by
  refine ⟨mark.sitePrivate,(keep _ 4 (.inl mark.sitePrivate) (by decide) (by decide)).trans mark.publicId,?_,fun p m => refs _ (mark.next p m)⟩
  intro p m
  obtain ⟨private_,den,pos,num,div⟩ := mark.crossing p m
  exact ⟨private_,den,pos,(keep _ 0 (.inl private_) (by decide) (by decide)).trans num,
    (keep _ 7 (.inl private_) (by decide) (by decide)).trans div⟩

/-- The site emitter installs the directory stamp and the public crossing
operand in the same allocation. -/
theorem emit_marked (s : Mem) (P : Set ℕ) (endAt : Point→EndRow) (key : SiteKey) (ends : Option (EndRow×EndRow))
    (owner : ℕ) (stop : Word) (ks : List SiteKey) (xs : List SiteRow) (rs : Stamps)
    (site : Segment s.heap stop xs) (names : StampRows s.heap stop rs) (coords : rs.map Prod.fst=xs.map SiteRow.addr)
    (marks : Marks s.heap P endAt ks xs) (alive : stop=.nil ∨ ∃i,stop=.ptr i ∧ i∈s.heap.keys) (bound : owner∈s.heap.keys) (reserved : ∀i∈P,i∈s.heap.keys)
    (left : s.reg 70=name (ends.map (fun es => es.1.addr))) (publicId : s.reg 73=crossingWord endAt key)
    (target : s.reg 72=.ptr owner) (tag : ∀a b,ends=some (a,b) → s.reg 71=.ptr b.addr ∧ a.Stored s.heap ∧ b.Stored s.heap)
    (public_ : ∀p∈crossingOf key,(endAt p).addr∉P ∧ CertificateDifference.Column s.heap ((endAt p).addr,(endAt p).column))
    (refs : ∀p∈crossingOf key,RefAt s.heap (endAt p).addr) (tail : s.reg 52=headTo stop xs) :
    let t := emission s
    let row : SiteRow := ⟨fresh s,ends⟩
    emitSite.Runs s t (1+1+fillSite.cost) (s.size+1) ∧ Segment t.heap stop (row::xs) ∧
      StampRows t.heap stop ((row.addr,owner)::rs) ∧ Marks t.heap P endAt (key::ks) (row::xs) ∧
      Allocated s.heap t.heap [row.addr] ∧ t.reg 52=.ptr row.addr ∧ (∀j : Reg,j∉[52,64] → t.reg j=s.reg j) := by
  obtain ⟨run,links,dir,alloc,word,head_,keep⟩ := emit_site s ends owner (s.reg 71) stop xs rs site names coords alive bound left rfl target tag tail
  refine ⟨run,links,dir,.cons ⟨fun m => fresh_unused s (reserved _ m),publicId ▸ word,?_,fun p m => let ⟨q,rd⟩ := refs p m; ⟨q,allocated_read alloc rd⟩⟩ (marks.allocated alloc),alloc,head_,keep⟩
  intro p m
  obtain ⟨priv,d,pos,num,den⟩ := public_ p m
  exact ⟨priv,d,pos,allocated_read alloc num,allocated_read alloc den⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
