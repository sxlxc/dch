module

public import DCH.Merger.ReversePatchTwin
public import DCH.Merger.ArchiveSpace
import Mathlib.Tactic

/-! The two threads have one cell per search handle. The archive volume already bounds their total length. Geometric order supplies unique labels for all allocation sites. -/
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



open ArchiveSpace Links

def count (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :=
  path.slots.length+(held other).length

theorem count_swap {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Exchange.Swapped ss rev next back) : count next back=count ss rev := by
  rw [count,count,(swapped ok).1,(swapped ok).2,Nat.add_comm]

theorem volume_slots (s : HeldSites tab p q) : (tokens s).length≤heldVolume s := by
  induction s with
  | done => exact Nat.zero_le _
  | step c _ ih =>
    rw [tokens,List.length_cons,heldVolume]
    omega

theorem volume_flat (bs : List Block) :
    (flat bs).length≤(bs.map (fun b => heldVolume b.cells)).sum := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [flat_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (volume_slots _) ih

theorem count_le (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    count path other≤ArchiveSpace.volume path other := by
  have x := path.slots_le
  have y := volume_flat other.blocks
  rw [count,held,List.length_map,ArchiveSpace.volume]
  omega

theorem slots_above (path : Sites table u w) {a : Slot} (m : a∈path.slots) :
    u.point.1≤a.1.1 := by
  induction path with
  | done => cases m
  | step c tail ih =>
    have low := c.width
    cases c with
    | forward =>
      rcases List.mem_cons.mp m with rfl|later
      · exact le_rfl
      exact low.le.trans (ih later)
    | reverse => exact low.le.trans (ih m)

theorem slots_unique (path : Sites table u w) : (refs path.slots).Nodup := by
  induction path with
  | done => exact List.nodup_nil
  | @step p q z c tail ih =>
    have low := c.width
    cases c with
    | forward =>
      rw [Sites.slots,Cell.save,refs,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro hit
      obtain ⟨b,m,eq⟩ := List.mem_map.mp hit
      have same : b.1=p.point := Option.some.inj eq
      exact low.not_ge ((slots_above tail m).trans_eq (congrArg Prod.fst same))
    | reverse => exact ih

theorem held_unique (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    (refs (held other)).Nodup := by
  rw [held,refs,List.map_map]
  exact archive_unique path other

end ReversePatch
end DCH.Merger
