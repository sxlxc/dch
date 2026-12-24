module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Query
public import DCH.Unified.Merger.DisjointCoreFront.ShadowAgreement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp Shadow
variable {f g : Heap} {lane : List Loc} {z : SiteData} {c : ProtectedColoring z.entries.length}

/-- The frame for an ordinary site can be checked before it belongs to an archive. -/
structure Reads (f : Heap) (lane : List Loc) (z : SiteData) : Prop where
  faces : ∀ {v n p}, ShadowNeighbors lane v n p →
    Facing f false v n ∧ Facing f true v p
  lines : ∀ l, l ∈ facingLine z.lo ∨ l ∈ facingLine z.hi → Stored f l

theorem Reads.mono (r : Reads f lane z) (inc : Seed.Contains f g) : Reads g lane z := by
  have liftFace {high v n} (a : Facing f high v n) : Facing g high v n := by
    obtain ⟨cache,⟨row,lk,ptr⟩,adj⟩ := a
    refine ⟨inc _ _ cache,⟨row,inc _ _ lk,ptr⟩,fun w m => ?_⟩
    obtain ⟨cw,u,lu,k⟩ := adj w m
    exact ⟨inc _ _ cw,u,inc _ _ lu,k⟩
  refine ⟨fun a => ⟨liftFace (r.faces a).1,liftFace (r.faces a).2⟩,fun l m => ?_⟩
  obtain ⟨lk,a,b,x,y⟩ := r.lines l m
  have lift_ {i p} (row : SymbolicCreate.TaggedPointRow f i p) :
      SymbolicCreate.TaggedPointRow g i p := by
    obtain ⟨_,rd,z⟩ := row
    exact ⟨_,inc _ _ rd,z⟩
  exact ⟨inc _ _ lk,inc _ _ a,inc _ _ b,fun v h => lift_ (x v h),fun v h => lift_ (y v h)⟩

theorem Reads.oracle (r : Reads f lane z) (checks : inspects lane z c) :
    SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
      (lineWord (facingLine z.hi)) z.entries c := by
  intro i s a inc left right ptr pay
  obtain ⟨v,n,p,key,adj,bits⟩ := checks i
  rw [key] at pay
  have h := r.mono inc
  obtain ⟨red,blue⟩ := h.faces adj
  obtain ⟨u,go,hu,rb,keep⟩ := runBit_runs 2 ptr pay red left (fun l e => h.lines l (.inl e))
  obtain ⟨t,run,ht,bb,kept⟩ := runBit_runs 3 ((keep 1 (by decide)).trans ptr)
    (v:=v) (high:=true) (n:=p) (by rwa [hu]) (by rwa [hu])
    ((keep 5 (by decide)).trans right) (fun l e => by rw [hu];exact h.lines l (.inr e))
  have sz : u.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) hu
  rw [bits]
  exact ⟨t,(Routine.seq_runs (Color.port 0) go run).mono
    (le_trans (by unfold Shadow.cost;omega) shadow_room) (by omega),
    ht.trans hu,(kept 2 (by decide)).trans rb,bb,fun j d e => (kept j e).trans (keep j d)⟩

def ExactColors {S : Finset Point} (rows : List (SiteInput S)) (red blue : Option Point)
    (c : ProtectedColoring z.entries.length) :=
  rows.length = z.entries.length ∧ ∀ i (hi : i < rows.length), c.inspect (i+1) =
    (decide (siteRed red rows[i]),decide (siteBlue blue rows[i]))

theorem pending_colors (r : Reads f lane z) (sub : z.inner ⊆ lane)
    (len : z.keys.length = z.inner.length) :
    ∀ᶠ t in levels, ∀ {S T : Finset Point} {G : Finset Shortcut} (l d : SiteEnd S T G)
      (rows : List (SiteInput S)), ChainAt lane t S → z.lo.matches t false l →
      z.hi.matches t true d → rows.map SiteInput.p = z.inner.map (Loc.eval t) →
      rows.Pairwise (fun u v => u.p.1 < v.p.1) →
      ∃ c, ExactColors (z:=z) rows l.redExit d.blueExit c ∧
        SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
          (lineWord (facingLine z.hi)) z.entries c := by
  have all : ∀ᶠ t in levels, ∀ i : Fin lane.length,
      Accurate false lane[i] lane[i.val+1]? z.lo t ∧
      Accurate true lane[i] (lane.take i.val).getLast? z.hi t :=
    eventually_all.mpr fun i => (accurate_eventually ..).and (accurate_eventually ..)
  filter_upwards [all] with t ready
  intro S T G l d rows chain lo hi items ord
  obtain ⟨c,bits⟩ := site_coloring rows ord l.redExit d.blueExit
  have hlen := congrArg List.length items
  simp only [List.length_map] at hlen
  have eq : rows.length = z.entries.length := by simp [SiteData.entries,len,hlen]
  refine ⟨eq ▸ c,⟨eq,fun i h => by rw [inspect_cast,bits i h]⟩,r.oracle ?_⟩
  intro i
  have ix : i.val < rows.length := eq.symm ▸ i.isLt
  have ii : i.val < z.inner.length := by omega
  have same : rows[i.val].p = z.inner[i.val].eval t := by
    have atKey := congrArg (fun a : List Point => a[i.val]?) items
    simpa [List.getElem?_map,ix,ii] using atKey
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (sub (List.getElem_mem ii))
  have adj : ShadowNeighbors lane z.inner[i.val] lane[j+1]? (lane.take j).getLast? :=
    ⟨j,hj,e,rfl,rfl⟩
  obtain ⟨red,blue⟩ := ready ⟨j,hj⟩
  simp only [Fin.getElem_fin,e] at red blue
  refine ⟨_,_,_,?_,adj,?_⟩
  · change z.entries[i.val].2 = _
    simp [SiteData.entries]
  rw [inspect_cast,bits _ ix]
  exact (colors_at chain adj _ same red blue lo hi).symm

end DCH.Unified.Merger.DisjointCoreTwoPhase
