module

public import DCH.Parametric.PublishedViews
public import DCH.Parametric.StageExchange

/-! Compare individual ghost changes to the population actually resident
in the mutable endpoint tree before and after a catalog publication. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

theorem family_append {h} (a b : List (View h)) : family (a++b)=family a ∪ family b := by
  ext B; simp only [mem_family,mem_union,List.mem_append]; aesop

theorem family_disjoint {h} {a b : List (View h)} (sep : separate (a++b)) : Disjoint (family a) (family b) := by
  apply disjoint_left.mpr
  intro C ha hb
  obtain ⟨⟨p,hp⟩,v,m,e⟩ := mem_family.mp ha
  obtain ⟨_,w,n,f⟩ := mem_family.mp hb
  exact disjoint_left.mp ((List.pairwise_append.mp sep).2.2 v m w n) (e ▸ hp) (f ▸ hp)

theorem covered_append {h} (a b : List (View h)) : covered (a++b)=covered a ∪ covered b := by
  ext p; simp only [mem_covered,mem_union,List.mem_append]; aesop

theorem covered_cons {h} (v : View h) (rest : List (View h)) : covered (v::rest)=v.lines ∪ covered rest := by
  ext p; simp [mem_covered]

theorem join_blocks {h V} {w : Population} {src rest : List (View h)} {tag : Point→ℕ} {s : Mutable V} {A}
    (ok : Agrees w (src++rest) tag s A) (sep : separate (src++rest)) (formed : View h)
    (eq : formed.lines=covered src) (rank : ℕ) :
    (w.after (.join (family src) rank)).blocks.erase ∅=family (formed::rest) := by
  have all := ok.blocks
  rw [family_append] at all
  have disj := family_disjoint sep
  ext B
  by_cases ne : B=∅
  · simp [ne,family]
  have nonempty : B≠∅ := ne
  have nz := nonempty_iff_ne_empty.mpr nonempty
  have belongs : B∈w.blocks ↔ B∈family src ∨ B∈family rest := by
    simpa only [mem_erase, and_iff_right nonempty,mem_union] using (Iff.of_eq (congrArg (B∈·) all))
  change B ∈ (insert ((family src).biUnion id) (w.blocks \ family src)).erase ∅ ↔ _
  rw [mem_erase,mem_insert,mem_sdiff,family_cover,←eq,belongs]
  rw [and_iff_right nonempty]
  have right : B ∈ family (formed::rest) ↔ B=formed.lines ∨ B∈family rest := by
    simp [mem_family,nz,eq_comm (a:=formed.lines) (b:=B)]
  rw [right]
  have outside : B∈family rest → B∉family src := fun mr ms => disjoint_left.mp disj ms mr
  tauto

theorem singleton_blocks {h V} {w : Population} {rest : List (View h)} {tag : Point→ℕ} {s : Mutable V} {A}
    (ok : Agrees w rest tag s A) (v : View h) (p : Point) (line : v.lines={p}) :
    (w.after (.singleton p)).blocks.erase ∅=family (v::rest) := by
  ext B; by_cases eq : B=∅
  · simp [eq,family]
  have nonempty : B≠∅ := eq
  have belongs : B ∈ w.blocks ↔ ∃ u∈rest,u.lines=B := by
    simpa only [mem_erase,mem_family,nonempty_iff_ne_empty,and_iff_right nonempty] using
      Iff.of_eq (congrArg (B∈·) ok.blocks)
  simp only [Population.after,mem_erase,mem_insert,mem_family,and_iff_right nonempty,
    nonempty_iff_ne_empty,List.mem_cons,exists_eq_or_imp,line,belongs]
  tauto

/-- The publication of a frame changes spans only for its own envelope
vertices. Its hidden lines retain a pre-existing hardware residency and
a protected span at least as wide as before. -/
theorem placement {V E h g} (hp : VerticalHeap V E) {point : ℕ→Point} {tag : Point→ℕ} {s : Mutable V}
    (arity : 2≤g) (pos : 0<h) (A : ℕ→Set ℝ) (sound : Sound hp point g A s)
    (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (gone : List ℕ) (born : List Payload) (old : ∀ i∈gone,i∈pool)
    (new_ : ∀ r∈born,∀ a∈r.arcs,tag a.point∈pool) (vs : List (View h)) (sep : separate vs)
    (tickets : ∀ p∈covered vs,point (tag p)=p) (issued : ∀ r∈born,r∈payloads vs)
    (w : Population) (blocks : w.blocks.erase ∅=family vs)
    (before : ∀ B∈family vs,∀ p∈B,p∉vertexFinset B → s.db.links.actual.owner (tag p)≠none →
      p∈w.retained ∧ w.span p⊆pledge s A (tag p))
    (B : ℕ→Set ℝ)
    (pub : Maintenance.Published (transact hp point tag g s gone born).ret B tag (payloads vs)) :
    let out := (transact hp point tag g s gone born).ret
    let next := snapshot vs tag out B
    let c := Change.place next.retained next.span
    PopulationGeometry w c ∧ Agrees (w.after c) vs tag out B := by
  let bs := family vs
  let out := (transact hp point tag g s gone born).ret
  let part := viewParts pos vs sep
  have guard := transaction_guard arity hp point tag s sound pool scope inj gone born old new_ (covered vs)
    bs (part:=part) (by rw [family_cover]) (view_disjoint sep) (by rw [family_cover]; exact tickets)
    (fun r m => (view_catalog_pos pos vs sep).choose_spec r |>.mp (issued r m)) B (activity_published pos sep pub)
  dsimp only
  refine ⟨?_,⟨blocks,rfl,rfl⟩⟩
  intro C m p hid
  obtain ⟨inC,_⟩ := mem_inter.mp (mem_sdiff.mp hid).1
  have nz : C≠∅ := nonempty_iff_ne_empty.mp ⟨_,inC⟩
  have prior : C∈bs := by change C∈family vs; rw [←blocks]; exact mem_erase.mpr ⟨nz,m⟩
  obtain ⟨prev,wide⟩ := guard C prior p hid
  obtain ⟨kept,sp⟩ := before C prior p inC (mem_sdiff.mp hid).2 (mem_filter.mp prev).2
  exact ⟨kept,sp.trans wide⟩

end DCH.Parametric.Outer.Catalog
