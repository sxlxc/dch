module

public import DCH.Merger.SeedCells
public import DCH.Merger.InitialRealArray
import Mathlib.Tactic

/-! Build the old site sequence on the already selected geometric
origins. One pass through the stream of selected records gives the chain
of open boundary cells and the resumable interior splitters. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "C" => PointCertificate S T H
local notation "A" => ColumnArray (UpperChain S)

inductive SeedTrace (tab : CandidateTable S) : A → {p q : End} → StoredSites p q → A → ℕ → Prop
  | done (arr : A) (p : End) : SeedTrace tab arr (.done p) arr 0
  | step {p q r : End} (arr : A) {c : StoredCell p q} {tail : StoredSites q r} (built : SeedCell tab arr c m)
      (rest : SeedTrace tab (tab.interval arr p.point q.point).rest tail last n) :
      SeedTrace tab arr (.step c tail) last ((tab.interval arr p.point q.point).work+m+n)

def seedBank (a : A) := SplitArray.potential a.keys.size+7*a.keys.size

theorem SeedPair.of_consecutive {Q : Finset C} (p q : End) (width : p.point.1 < q.point.1)
    (inside : p.Inside q) (adj : p.Consecutive Q q)
    (hp : ∀ c, p = .selected c → c ∈ Q) (hq : ∀ c, q = .selected c → c ∈ Q) : SeedPair Q p q := by
  refine ⟨width.le,?_⟩
  cases p with
  | equality => trivial
  | selected a =>
    cases q with
    | equality => trivial
    | selected b => exact ⟨width,hp a rfl,hq b rfl,adj,inside⟩

theorem CandidateTable.seed_cost (t : CandidateTable S) (a : A) (p q : Point) {n} (bound : n ≤ 7*(t.interval a p q).handle.size+5) :
    (t.interval a p q).work+n+seedBank (t.interval a p q).rest ≤ seedBank a+35 := by
  have cost := t.interval_cost a p q
  have size := t.interval_size a p q
  dsimp only at cost size
  unfold seedBank
  omega

theorem seed_core {Q : Finset C} (maximal : PointCertificate.Maximal Q) (p b : End) (lt : p.point.1 < b.point.1)
    (inside : p.Inside b) (hp : ∀ c, p=.selected c → c∈Q) (hb : ∀ c, b=.selected c → c∈Q)
    (cs : List C) (sorted : cs.Pairwise (fun a b => a.origin.1 < b.origin.1))
    (exactly : ∀ c, c∈cs ↔ c∈Q ∧ p.point.1 < c.origin.1 ∧ c.origin.1 < b.point.1)
    (tab : CandidateTable S) (arr : A) (valid : ∀ x∈Icc p.point.1 b.point.1, arr.Valid x) :
    ∃ (sites : StoredSites p b) (last : A) (work : ℕ), SeedTrace tab arr sites last work ∧ sites.Framed tab ∧
      sites.cuts = cs.map (fun c => c.origin.1) ++ [b.point.1] ∧
      work+sites.energy+seedBank last ≤ seedBank arr+35*(cs.length+1) := by
  induction cs generalizing p arr with
  | nil =>
    have adj : p.Consecutive Q b := by
      intro c h
      by_contra! bad
      exact List.not_mem_nil ((exactly c).mpr ⟨h,bad.1,bad.2⟩)
    have pair := SeedPair.of_consecutive p b lt inside adj hp hb
    obtain ⟨cell,w,run,frame,cost⟩ := initialize_cell Q maximal tab arr p b pair (valid _ ⟨le_rfl,lt.le⟩) (valid _ ⟨lt.le,le_rfl⟩)
    have pay := tab.seed_cost arr p.point b.point cost
    refine ⟨_,_,_,.step arr run (.done _ b),⟨frame,trivial⟩,rfl,?_⟩
    simp only [StoredSites.energy,List.length_nil,zero_add,add_zero,Nat.mul_one]
    omega
  | cons c cs ih =>
    obtain ⟨cq,ac,cb⟩ := (exactly c).mp List.mem_cons_self
    have cv : ∀ d, (SiteEnd.selected c : End) = .selected d → d ∈ Q := fun d eq => SiteEnd.selected.inj eq ▸ cq
    have adj : p.Consecutive Q (.selected c) := by
      intro d hd
      by_contra! h
      have mem := (exactly d).mpr ⟨hd,h.1,h.2.trans cb⟩
      rcases List.mem_cons.mp mem with rfl|dm
      · exact h.2.false
      · exact (List.pairwise_cons.mp sorted).1 d dm |>.not_gt h.2
    have sub : p.Inside (.selected c) := fun v hv hx => inside v hv ⟨hx.1,hx.2.trans cb.le⟩
    have pair := SeedPair.of_consecutive p (.selected c) ac sub adj hp cv
    have l := valid _ ⟨le_rfl,lt.le⟩
    have r := valid c.origin.1 ⟨ac.le,cb.le⟩
    obtain ⟨cell,w,run,frame,cost⟩ := initialize_cell Q maximal tab arr p (.selected c) pair l r
    have pay := tab.seed_cost arr p.point c.origin cost
    have next (d : C) : d ∈ cs ↔ d ∈ Q ∧ c.origin.1 < d.origin.1 ∧ d.origin.1 < b.point.1 := by
      constructor
      · intro dm
        have ⟨qd,_,db⟩ := (exactly d).mp (.tail _ dm)
        exact ⟨qd,(List.pairwise_cons.mp sorted).1 d dm,db⟩
      · rintro ⟨qd,cd,db⟩
        exact (List.mem_cons.mp ((exactly d).mpr ⟨qd,ac.trans cd,db⟩)).resolve_left
          (fun e => cd.ne (congrArg (fun s : C => s.origin.1) e.symm))
    obtain ⟨tail,last,n,more,fr,keys,work⟩ := ih (.selected c) cb (fun v hv hx => inside v hv ⟨ac.le.trans hx.1,hx.2⟩) cv
      (List.pairwise_cons.mp sorted).2 next (tab.interval arr p.point c.origin).rest
      (fun x h => tab.interval_rest arr p.point c.origin ac.le l r (valid x ⟨ac.le.trans h.1,h.2⟩) h.1)
    refine ⟨_,_,_,.step arr run more,⟨frame,fr⟩,?_,?_⟩
    · change c.origin.1::tail.cuts = _
      rw [keys]; rfl
    · change (tab.interval arr p.point c.origin).work+w+n+(cell.energy+tail.energy)+seedBank last ≤ _
      simp only [List.length_cons]; omega

theorem initialize_stored_streak (Q : List C) (maximal : PointCertificate.Maximal Q.toFinset) (sort : Q.Pairwise (fun a b => a.origin.1 < b.origin.1))
    (e f : EdgeEquality S T H) (width : e.point.1 < f.point.1) (inside : (SiteEnd.equality e).Inside (.equality f))
    (tab : CandidateTable S) (arr : A) (valid : ∀ x∈Icc e.point.1 f.point.1, arr.Valid x) :
    let selected := Q.filter (fun c => e.point.1 < c.origin.1 ∧ c.origin.1 < f.point.1)
    ∃ (sites : StoredSites (.equality e) (.equality f)) (last : A) (work : ℕ), SeedTrace tab arr sites last work ∧ sites.Framed tab ∧
      sites.cuts = selected.map (fun c => c.origin.1) ++ [f.point.1] ∧
      work+sites.energy+seedBank last ≤ seedBank arr+35*(selected.length+1) := by
  apply seed_core maximal (.equality e) (.equality f) width inside (by simp) (by simp) _ (sort.filter _) _ tab arr valid
  intro c; simp [SiteEnd.point]

end DCH.Merger
