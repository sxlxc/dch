module

public import DCH.Merger.Machine.LostEqualityCommit

/-! An emitted site needs one guard, its optional pair of equality
faces, and its public crossing marker. The local phase returns these
from the actual bands. Chaining guards backwards uses four spare
fields, leaving the owner-pair link and incoming-site stamp intact. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical

structure Draft where
  key : SiteKey
  ends : Option (EndRow×EndRow)

def Draft.left (d : Draft) := name (d.ends.map (fun p => p.1.addr))
def Draft.right (d : Draft) := name (d.ends.map (fun p => p.2.addr))
def guardHead (owner : SiteKey→ℕ) : List Draft→Word
  | [] => .nil
  | d::_ => .ptr (owner d.key)

structure Draft.Ready (h : Storage) (P : Set ℕ) (pub : Point→EndRow) (d : Draft) : Prop where
  faces : ∀a b,d.ends=some (a,b) → a.Stored h ∧ b.Stored h
  public_ : ∀q∈crossingOf d.key,(pub q).addr∉P ∧ CertificateDifference.Column h ((pub q).addr,(pub q).column)
  refs : ∀q∈crossingOf d.key,RefAt h (pub q).addr

structure Draft.OnGuard (h : Storage) (owner : SiteKey→ℕ) (pub : Point→EndRow) (d : Draft) (tail : Word) : Prop where
  first : read h (owner d.key) 6=some d.left
  prev : read h (owner d.key) 1=some tail
  last : read h (owner d.key) 2=some d.right
  tag : read h (owner d.key) 4=some (crossingWord pub d.key)

def Pending (h : Storage) (owner : SiteKey→ℕ) (pub : Point→EndRow) : List Draft→Prop
  | [] => True
  | d::ds => Draft.OnGuard h owner pub d (guardHead owner ds) ∧ Pending h owner pub ds

structure Built (h : Storage) (P : Set ℕ) (owner : SiteKey→ℕ) (pub : Point→EndRow)
    (stop : Word) (ds : List Draft) (xs : List SiteRow) (rs : Stamps) : Prop where
  links : Segment h stop xs
  stamps : StampRows h stop rs
  cells : rs.map Prod.fst=xs.map SiteRow.addr
  owners : rs.map Prod.snd=ds.map (fun z => owner z.key)
  ends : xs.map SiteRow.ends=ds.map Draft.ends
  marks : Marks h P pub (ds.map Draft.key) xs

variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

theorem Draft.Ready.allocated {ids} (al : Allocated h k ids) (r : Draft.Ready h P pub d) :
    Draft.Ready k P pub d := by
  refine ⟨fun a b eq => ⟨EndRow.allocated al (r.faces a b eq).1,EndRow.allocated al (r.faces a b eq).2⟩,?_,?_⟩
  · intro q m
    obtain ⟨off,b,pos,num,den⟩ := r.public_ q m
    exact ⟨off,b,pos,allocated_read al num,allocated_read al den⟩
  · intro q m
    obtain ⟨w,rd⟩ := r.refs q m
    exact ⟨w,allocated_read al rd⟩

theorem Pending.allocated {ids} (al : Allocated h k ids) (r : Pending h owner pub ds) :
    Pending k owner pub ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    exact ⟨⟨allocated_read al r.1.first,allocated_read al r.1.prev,allocated_read al r.1.last,
      allocated_read al r.1.tag⟩,ih r.2⟩

theorem Built.length (b : Built h P owner pub stop ds xs rs) : xs.length=ds.length := by
  simpa only [List.length_map] using congrArg List.length b.ends

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S T G

def draftOf (faces : Point→EndRow) : {a b : End} → Historical.Cell table a b → Draft
  | _,_,.forward _ b _ _ _ => ⟨ownerKey b,none⟩
  | _,_,.reverse e f _ _ => ⟨ownerKey (.equality f),some (faces e.point,faces f.point)⟩

def drafts (faces : Point→EndRow) : {a b : End} → Sites table a b → List Draft
  | _,_,.done _ => []
  | _,_,.step cell rest => draftOf faces cell::drafts faces rest

theorem draft_keys (faces : Point→EndRow) {a b : End} (ss : Sites table a b) :
    (drafts faces ss).map Draft.key=ss.records.map ownerKey := by
  induction ss with
  | done => rfl
  | step c _ ih => cases c <;> simp only [drafts,Sites.records,List.map_cons,ih,draftOf]

theorem draft_count (faces : Point→EndRow) {a b : End} (ss : Sites table a b) :
    (drafts faces ss).length=ss.records.length := by
  simpa only [List.length_map] using congrArg List.length (draft_keys faces ss)

theorem draft_image (faces : Point→EndRow) {a b : End} (ss : Sites table a b)
    (ends : xs.map SiteRow.ends=(drafts faces ss).map Draft.ends) :
    SiteImage (fun e => faces e.point) ss xs := by
  induction ss generalizing xs with
  | done =>
    cases xs with
    | nil => exact .nil _
    | cons => cases ends
  | step cell _ ih =>
    cases xs with
    | nil => cases ends
    | cons v tail =>
      obtain ⟨head,rest⟩ := List.cons.inj ends
      cases cell with
      | forward _ _ old sound width => exact .forward v head old sound width (ih rest)
      | reverse e f width neg =>
        exact SiteImage.reverse (row:=fun g => faces g.point) (e:=e) (f:=f) v head width neg (ih rest)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
