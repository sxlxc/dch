module
public import DCH.Unified.Merger.Splitter.ProbeClosed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree ProtectedSearch

/-- Four items, only the first red, no blue. -/
def tieColors : ProtectedColoring 4 := ⟨1,4⟩

theorem tie_replay :
    Replay.Path (OracleArray.Slice.all 4).inspect tieColors.inspect
      (.old (Replay.start 4)) 2 4 :=
  .paused (by rfl) (.hit (by rfl))

theorem tie_array :
    ((OracleArray.State.start (OracleArray.Slice.all 4) |>.shrink
      (OracleArray.Slice.all_shrinks tieColors)).query ⟨tieColors.inspect,fun _ => rfl⟩).reply =
        .split 4 (by simp [tieColors,ProtectedColoring.Uncolored]) := by
  rw [OracleArray.State.query]
  rfl

/-- The initial public tree comparison is at the end of the first
leaf, while the scalar replay begins at boundary zero. -/
theorem tie_tree {ι : Type} {t : Links ι ℕ} {L : Layout t} {c : ProtectedColoring L.n} (g : SplitterTree.Guards (L:=L) c)
    (first : L.stop g.left = 1) (lo : g.lo = 0) (hi : g.hi = 4)
    (red : c.redEnd.val = 1) (blue : c.beforeBlue.val = 4)
    (hb : SplitterTree.bound (n:=L.n) g.lo g.hi g.depth) :
    ∃ hit, (SplitterTree.run (.up g hb)).reply = .found 2 hit := by
  have a : SplitterTree.leftBoundary g = 1 := by simp [SplitterTree.leftBoundary,first,lo,hi]
  have seen : probe c.inspect (SplitterTree.leftBoundary g) = .found 2 := by
    simp [a,probe,ProtectedColoring.inspect,red,blue]
  have pick : ∃ hit near, SplitterTree.choose g = .found 2 hit near := by
    unfold SplitterTree.choose
    dsimp only
    split <;> rename_i eq <;> rw [seen] at eq <;> first | contradiction | cases eq; exact ⟨by unfold ProtectedColoring.Uncolored;omega,by omega,rfl⟩
  obtain ⟨hit,near,pick⟩ := pick
  refine ⟨hit,?_⟩
  rw [SplitterTree.run,SplitterTree.step,pick]

private theorem initialTie {ι : Type} {t : Links ι ℕ} {L : Layout t}
    {c d : ProtectedColoring L.n} (hm : c.Shrinks d)
    {l r : ι} (lh : L.height l = 0) (rh : L.height r = 0)
    (first : L.start l = 0) (last : L.stop r = L.n) (size : L.n = 4)
    (red : d.redEnd.val = 1) (blue : d.beforeBlue.val = 4) :
    ∃ hit, (SplitterTree.run ((SplitterTree.start c l r lh rh first last).shrinks hm)).reply =
      .found 2 hit := by
  unfold SplitterTree.start SplitterTree.State.shrinks
  apply tie_tree _ _ rfl size red blue
  change L.stop l = 1
  rw [L.leafWidth l lh,first]

/-- The very first response of the tree behind the public `.tree` branch. -/
theorem tie_public :
    ∃ pivot, ((SplitterTree.buildClosed ([0,1,2,3] : List ℕ) (by decide)).query tieColors
      (OracleArray.Slice.all_shrinks tieColors)).response = .split 2 pivot := by
  unfold SplitterTree.Closed.query
  simp only
  have aux : ∃ hit, (SplitterTree.run
      ((SplitterTree.buildClosed ([0,1,2,3] : List ℕ) (by decide)).position.shrinks
        (OracleArray.Slice.all_shrinks tieColors))).reply = .found 2 hit := by
    unfold SplitterTree.buildClosed SplitterTree.close
    dsimp only
    apply initialTie (L:=Bulk.layout 4 (by decide)) (d:=tieColors) <;> rfl
  obtain ⟨hit,eq⟩ := aux
  rw [eq]
  exact ⟨_,rfl⟩


/-- A public answer and a machine reply have the same suspension status.
Both returned ranks are uncolored. When there is just one such rank the
candidate must be exactly the public pivot. -/
def PublicMatch {keys : List ℝ} (c : ProtectedColoring keys.length)
    (xs : List FingerTree24Mut.Item) (s : Mem) : TreeSplitter.Answer ℝ keys → Prop
  | .pause next => s.reg 21 = .nil ∧ next.colors = c ∧ ∀ i, ¬c.Uncolored i
  | .split l pivot r => ∃ i j, c.Uncolored i ∧ c.Uncolored j ∧
      s.reg 21 = leafAddr xs i ∧ l.items = keys.take j ∧ r.items = keys.drop (j-1) ∧
      l.items.getLast? = some pivot ∧ r.items.head? = some pivot ∧
      ((∀ a b, c.Uncolored a → c.Uncolored b → a = b) → i = j)

theorem publicQuery_runs {keys : List ℝ} {xs : List FingerTree24Mut.Item}
    {s : Mem} {valid : Word → Prop} {test : Word → Bool × Bool} {color : Code} {cost : ℕ}
    {old new : ProtectedColoring keys.length} {st : OracleArray.State old}
    {root phi : ℕ} {owned frame : Rows}
    (a : ClosedRep s xs valid st root phi owned frame)
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (hm : old.Shrinks new) (f : OracleArray.Oracle new)
    (marks : ∀ i, test (leafAddr xs i) = f.read i)
    (state : TreeSplitter.Closed ℝ keys) (same : state.colors = old)
    (ordered : keys.Pairwise (· < ·)) (vals : xs.map FingerTree24Mut.Item.key = keys) :
    ∃ t, (queryRoutine color).Runs s t
        ((2*cost+34)*(2*((st.shrink hm).query f).rounds)+3) s.size ∧
      t.heap = s.heap ∧ PublicMatch new xs t (state.query ordered new (same.symm ▸ hm)).val ∧
      (∀ i, new.Uncolored i → ∃ it ∈ xs, leafAddr xs i = .ptr it.addr ∧ keys[i-1]? = some it.key) := by
  obtain ⟨t,run,heap,_,_,rep⟩ := queryRoutine_runs oracle a.linked a.nil hm f marks
  refine ⟨t,run,heap,?_,?_⟩
  · obtain ⟨out,good⟩ := state.query ordered new (same.symm ▸ hm)
    cases e : ((st.shrink hm).query f).reply with
    | pause next cover =>
      rw [e] at rep
      cases out with
      | pause => exact ⟨rep.1,good⟩
      | split =>
        obtain ⟨j,hit,_⟩ := good
        exact (cover j hit).elim
    | split i hit =>
      rw [e] at rep
      cases out with
      | pause => exact (good.2 i hit).elim
      | split =>
        obtain ⟨j,hj,l,r,p,q⟩ := good
        exact ⟨i,j,hit,hj,rep,l,r,p,q,fun unique => unique _ _ hit hj⟩
  · intro i hit
    obtain ⟨lo,hi⟩ := hit.real
    rw [←a.length] at hi
    have lt : i-1 < xs.length := by omega
    refine ⟨xs[i-1],List.getElem_mem lt,leafAddr_item lo hi,?_⟩
    rw [←vals,List.getElem?_map,List.getElem?_eq_getElem lt];rfl

end DCH.Unified.Merger.Splitter
