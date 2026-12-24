module
public import DCH.Unified.Merger.TwoPhaseEngine.SpawnRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open ColumnRay

variable {s₀ s₁ : Splitter.Mem} {back : Bool} {v nbr : Loc} {i j k : ℕ}

theorem child_present (built : Divide.Built s₀ s₁ back z v nbr i j k) :
    Present s₁.heap (childShot s₀ back z v nbr i j k) back := by
  obtain ⟨ln,bd,head⟩ := built.rows
  refine ⟨head,?_,_,ln,?_⟩
  · cases back <;> exact bd
  funext p
  fin_cases p <;> rfl

theorem child_fresh (built : Divide.Built s₀ s₁ back z v nbr i j k) :
    ∀ a ∈ (childShot s₀ back z v nbr i j k).cells back, a ∉ s₀.heap := by
  intro a mem
  have js : j ∉ s₀.heap := fun m => built.freshBound (Finmap.mem_insert.mpr (.inr m))
  have ks : k ∉ s₀.heap := fun m => built.freshHeader
    (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr m))))
  have eq : (childShot s₀ back z v nbr i j k).cells back = [k,j,i] := by cases back <;> rfl
  rw [eq] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ks
  · exact js
  exact built.fresh

structure Fingers (j : ColumnRay.Shot) (site : SiteData) (p q : Word) : Prop where
  root : j.site.handle = site.handle
  data : j.site.entries = site.entries
  phi : j.site.splitterPhi = site.splitterPhi
  heap : j.site.storage = site.storage
  open_ : j.site.closed = false
  first : j.p = p
  last : j.q = q

theorem child_pair {x₁ y left right : SiteData}
    (out : Divide.Children s' t z left right x₁ y lowWord highWord) :
    ∃ a b : ColumnRay.Shot, a.site = x₁ ∧ b.site = y ∧ Present t.heap a true ∧
      Present t.heap b false ∧ (a.cells true).Disjoint (b.cells false) ∧
      a.site.inner = left.inner ∧ b.site.inner = right.inner ∧
      a.site.polarity = left.polarity ∧ b.site.polarity = right.polarity ∧
      (a.bound true).vertex = (b.bound false).vertex ∧
      (low s').reg 3 = .ptr (a.bound true).vertex.cache ∧
      (∀ i ∈ a.cells true ++ b.cells false, i ∉ s'.heap.erase z.addr) ∧
      Seed.Contains (s'.heap.erase z.addr) t.heap ∧
      Fingers a left ((low s').reg 24) ((low s').reg 25) ∧
      Fingers b right ((low s').reg 8) ((low s').reg 9) ∧
      a.l = lowWord ∧ b.r = highWord ∧
      SpawnRows (s'.heap.erase z.addr) t.heap left right a b := by
  obtain ⟨u,v,i,j,k,m,n,o,prev,next,w,release,pivot,r,l,rfl,rfl⟩ := out.created
  have rpr := child_present r
  have right' : Present t.heap (childShot (low u) false right w prev i j k) false :=
    ⟨l.frame _ _ rpr.site,l.frame _ _ rpr.bound,by
      obtain ⟨_,rd,eq⟩ := rpr.line
      exact ⟨_,l.frame _ _ rd,eq⟩⟩
  rw [←release.heap]
  refine ⟨_,_,rfl,rfl,child_present l,right',?_,rfl,rfl,rfl,rfl,rfl,pivot,?_,
    fun _ _ rd => l.frame _ _ (r.frame _ _ rd),
    ⟨rfl,rfl,rfl,rfl,rfl,
      (r.kept 24 (by decide) (by decide)).trans (release.keep _ (by decide)),
      (r.kept 25 (by decide) (by decide)).trans (release.keep _ (by decide))⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,release.keep 8 (by decide),release.keep 9 (by decide)⟩,
    (r.kept 12 (by decide) (by decide)).trans release.first,release.last,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,r,l,rfl,rfl⟩⟩
  · exact fun _ ml mr => child_fresh l _ ml (rpr.mem _ mr)
  intro a ma
  rcases List.mem_append.mp ma with ml|mr
  · intro member
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp member
    exact child_fresh l _ ml (Finmap.mem_of_lookup_eq_some (r.frame _ _ lk))
  exact child_fresh r _ mr


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
