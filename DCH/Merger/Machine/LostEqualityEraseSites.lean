module

public import DCH.Merger.Machine.LostEqualityDropSites

/-! Clearing an old site cannot destroy an equality operand or
its face, as field zero of a site is a pointer or null and the
corresponding field of every crossing is a scalar. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column)
open scoped Classical

variable {h : Storage} {P : Set ℕ} {ids : List ℕ} {j : ℕ}
  {loc room : Point→ℕ} {face pub : Point→EndRow} {owner : SiteKey→ℕ}

def OldSites (h : Storage) (P : Set ℕ) (ids : List ℕ) :=
  ∀i∈ids,i∉P ∧ ∃u,read h i 0=some (name u)

theorem drop_read (h : Storage) (f : Fin 9) (off : j∉ids) :
    read (eraseAll h ids) j f=read h j f := by
  simp [FingerTree.Code.read,eraseAll_lookup,off]

theorem OldSites.column (old : OldSites h P ids) {r} (col : Column h r) : r.1∉ids := by
  intro m
  obtain ⟨_,u,rd⟩ := old _ m
  obtain ⟨b,_,num,_⟩ := col
  rw [rd] at num
  cases u <;> simp [name] at num

theorem OldSites.preserve (old : OldSites h P ids) {r} (col : Column h r) :
    Column (eraseAll h ids) r := by
  have off := old.column col
  obtain ⟨b,pos,num,den⟩ := col
  exact ⟨b,pos,(drop_read _ 0 off).trans num,(drop_read _ 7 off).trans den⟩

theorem OldSites.endRow (old : OldSites h P ids) {e : EndRow} (st : e.Stored h) : e.Stored (eraseAll h ids) :=
  ⟨old.preserve st.column,fun g => (drop_read _ _ (old.column st.column)).trans (st.shells g)⟩

theorem OldSites.stream (old : OldSites h P ids) {xs : List SiteRow} (st : Stream h xs)
    (dis : ∀v∈xs,v.addr∉ids) : Stream (eraseAll h ids) xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    have same (f) := drop_read h f (dis v List.mem_cons_self)
    refine ⟨⟨(same 1).trans st.1.1,(same 0).trans st.1.2.1,?_⟩,ih st.2 (fun _ m => dis _ (.tail _ m))⟩
    intro a b m
    obtain ⟨link,l,r⟩ := st.1.2.2 a b m
    exact ⟨(same 2).trans link,old.endRow l,old.endRow r⟩

theorem OldSites.markers (old : OldSites h P ids) {xs ks} (ms : Marks h P pub ks xs)
    (dis : ∀v∈xs,v.addr∉ids) : Marks (eraseAll h ids) P pub ks xs := by
  induction ms with
  | nil => exact .nil
  | cons mark _ ih =>
    refine .cons ⟨mark.sitePrivate,(drop_read _ _ (dis _ List.mem_cons_self)).trans mark.publicId,
      fun q m => ⟨(mark.crossing q m).1,old.preserve (mark.crossing q m).2⟩,?_⟩
      (ih (fun _ m => dis _ (.tail _ m)))
    exact fun q m => (mark.next q m).copy (drop_read _ _ (old.column (mark.crossing q m).2))

def OffShell (ids : List ℕ) (loc : Point→ℕ) (q : Physical.Cell) :=
  q.addr∉ids ∧ q.base∉ids ∧ loc q.point∉ids

theorem OldSites.route (old : OldSites h P ids) (private_ : ∀q,room q∈P)
    {q} (r : Routing h loc room q) (off : OffShell ids loc q) : Routing (eraseAll h ids) loc room q := by
  refine ⟨⟨(drop_read _ _ off.1).trans r.payload.1,base_copy r.payload.2
    (fun f _ => drop_read _ _ off.2.1)⟩,(drop_read _ _ off.1).trans r.backlink,(drop_read _ _ off.2.2).trans r.target,?_⟩
  rw [eraseAll_keys]
  exact Finset.mem_sdiff.mpr ⟨r.live,fun m => (old _ (List.mem_toFinset.mp m)).1 (private_ _)⟩

private theorem keys_erase {as_ bs} (data : Keys h as_ bs)
    (safe : ∀i∈as_,i∉ids) : Keys (eraseAll h ids) as_ bs := by
  induction data with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons ((drop_read _ _ (safe _ List.mem_cons_self)).trans r)
      (ih (fun _ m => safe _ (.tail _ m)))

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S T G

theorem MarkedSites.erase {a b : End} {ss : Sites table a b} {start xs D side}
    (stored : MarkedSites h face pub owner ss start xs P D loc room side)
    (old : OldSites h P ids) (private_ : ∀q,room q∈P)
    (header : start∉ids) (dis : ∀v∈xs,v.addr∉ids)
    (owners : ∀i∈(a::ss.records).map (fun z => owner (ownerKey z)),i∉ids)
    (sources : ∀v∈xs,∀i j,v.ends=some (i,j) → ∀e∈[i,j],∀p∈e.edge,OffShell ids loc p.1 ∧ OffShell ids loc p.2) :
    MarkedSites (eraseAll h ids) face pub owner ss start xs P D loc room side := by
  have r := stored.resident
  refine ⟨⟨r.image,⟨keys_erase r.directory.names owners,(drop_read _ _ header).trans r.directory.initial,
    old.stream r.directory.links dis⟩,r.unique,?_,?_⟩,(drop_read _ _ header).trans stored.header,
    old.markers stored.marks dis⟩
  · intro v m
    refine ⟨(r.data v m).1,?_⟩
    intro i j eq e me pair mp
    have off := sources v m i j eq e me pair mp
    have paths := (r.data v m).2 i j eq e me pair mp
    exact ⟨old.route private_ paths.1 off.1,old.route private_ paths.2 off.2⟩
  · intro q m g
    have same := drop_read h (field side g) (ids:=ids) (j:=room q) (fun hit => (old _ hit).1 (private_ q))
    exact ⟨fun i mi => same.trans ((r.incidence q m g).1 i mi),fun no => same.trans ((r.incidence q m g).2 no)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
