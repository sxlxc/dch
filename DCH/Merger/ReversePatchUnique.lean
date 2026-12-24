module

public import DCH.Merger.ReversePatchRun
public import DCH.Merger.ReversePatchLayout
import Mathlib.Tactic

/-! The left endpoints of the search handles form a strictly ordered list. They therefore label the cells of the reverse thread without collisions, even at adjacent blocks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReversePatch
open ReverseJobs ReverseWing

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}



open Links

theorem within (s : HeldSites tab p q) {a : Slot} (m : a∈tokens s) :
    p.point.1≤a.1.1 ∧ a.1.1<q.point.1 := by
  induction s with
  | done => cases m
  | step c tail ih =>
    rcases List.mem_cons.mp m with rfl|later
    · exact ⟨le_rfl,c.order.1.trans_le tail.order⟩
    · obtain ⟨lo,hi⟩ := ih later
      exact ⟨c.order.1.le.trans lo,hi⟩

theorem unique (s : HeldSites tab p q) : (refs (tokens s)).Nodup := by
  induction s with
  | done => exact List.nodup_nil
  | @step p q z c t ih =>
    simp only [tokens,refs,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    rintro h
    obtain ⟨b,m,eq⟩ := List.mem_map.mp h
    have same : b.1=p.point := Option.some.inj eq
    exact c.order.1.not_ge ((within t m).1.trans_eq (congrArg Prod.fst same))

theorem distinct (ord : OrderedBlocks blocks) : (refs (flat blocks)).Nodup := by
  induction blocks with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ord
    rw [flat_cons,refs,List.map_append]
    refine List.nodup_append'.mpr ⟨unique _,ih tail,?_⟩
    intro i low high
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp low
    obtain ⟨z,mz,same⟩ := List.mem_map.mp high
    obtain ⟨a,ma,cell⟩ := List.mem_flatMap.mp mz
    have eq : z.1=u.1 := Option.some.inj same
    have upper : u.1.1<b.b.point.1 := (within b.cells mu).2
    have lower : a.a.point.1≤z.1.1 := (within a.cells cell).1
    exact upper.not_ge (((before a ma).trans lower).trans_eq (congrArg Prod.fst eq))

theorem archive_unique (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    (refs (flat other.blocks)).Nodup :=
  distinct (layout path other).sorted

end ReversePatch
end DCH.Merger
