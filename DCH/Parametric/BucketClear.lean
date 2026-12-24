module

public import DCH.Parametric.BucketSnapshot
public import DCH.Parametric.BucketReplenish
import Mathlib.Tactic

/-! The native clear returns the same ordered members as the abstract
bucket operation and reclaims its resident in linear time. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry names front)
open scoped Classical

def clear : Routine 45 6 := .seq 42 snapshot drain

theorem clear_runs (s : Full) {hp : VerticalHeap H cost} {c e D page point db m u} (old : Joint c e D page point s.heap db.links m)
    (align : Aligned c page m db) (valid : Valid hp point db) (head : Ref.head u∈c.nodes.live)
    (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    let result := (BucketMemory.clear hp db u).ret
    ∃t b copied xs,clear.Runs s t (62+192*result.2.length) (s.size+result.2.length) ∧
      Snapshot s.heap copied c e D page point db.links m xs u ∧
      Transition c e D page point copied t.heap m b result.1 ∧ ResidentFleet.assets D b≤ResidentFleet.assets D m ∧
      t.reg 39=front xs ∧ t.reg 44=front xs := by
  let ids := (Incidence.enumerate db.links.actual u).ret
  obtain ⟨a,xs,start,z,root,cursor⟩ := snapshot_runs s old head ptr
  have small : Disjoint (names xs) c.areaAll := z.free.mono_right (fun _ hi => Finset.mem_union_right _ (Finset.mem_union_right _ hi))
  obtain ⟨t,b,run,done_,credits,cursors⟩ := drain_runs a xs ids z.joint align head (root.trans ptr) cursor z.packet.body z.order z.live small
  have member := (clear_ok hp point db valid u).2.2.2.2.1
  have subset : contents db u⊆ids.toFinset.image point := by
    intro p hp
    obtain ⟨i,own,eq⟩ := (valid.2.2 _ _).mp hp
    exact Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr ((member i).mpr own),eq⟩
  have count := (Finset.card_le_card subset).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  have coords := congrArg Prod.fst (align.slots u head)
  change (m (page u)).image.points=contents db u at coords
  have size : a.size=s.size+ids.length := z.size
  exact ⟨t,b,a.heap,xs,(Routine.seq_runs 42 start run).mono (by
    change (14+17*ids.length)+1+(47+147*ids.length+28*(m (page u)).image.points.card)≤62+192*ids.length
    rw [coords];omega) (by change max (s.size+ids.length) a.size≤_;rw [size,max_self];rfl),
    z,done_,credits,cursors⟩

end DCH.IntervalTree.BucketMemory.Native
