module

public import DCH.Merger.Machine.ClippedStitchRelease
public import DCH.Merger.Machine.ClippedStitchSpace
import Mathlib.Tactic

/-! Finish the clipped-chain update using the actual local roof, old
exterior heads, and the exact middle identified by the strict scan.
Both temporary streams are reclaimed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Capture

def finishWindow : Routine R F := .seq 5 stitchScan <| .seq 5 wire <| .seq 5 (reclaim 149 true) (reclaim 144 false)
def passWork (reg : Reg) (keep : Bool) (n : ℕ) := (reclaimStart reg keep).cost+1+reclaimCost n
def finishWork (core mid second first : ℕ) := stitchWork core+1+(joinWork mid+1+(passWork 149 true second+1+passWork 144 false first))

theorem finish_window_frame (s : Mem) {base raw core l c r loc} (w : WingPorts s l r loc) (roof : LocalRoof s raw core base)
    (old : ∀p∈l++r,loc p∈base) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (split : (Scan.build (l.head?.toList++core++r.head?.toList)).1=l.head?.toList++c++r.head?.toList) :
    let second := (l.head?.toList++core++r.head?.toList).length
    ∃t,finishWindow.Runs s t (finishWork core.length c.length second raw.length) (s.size+second) ∧
      t.size+raw.length=s.size+c.length ∧ Nonempty (JoinedChain t s.heap.keys l c r loc) ∧
      (∀j : Reg,j.val<143 → t.reg j=s.reg j) ∧
      (t.reg 147=wingEnd loc l ∧ t.reg 148=wingEnd loc r) ∧
      ∀i∈base,i∈s.heap.keys → ∀f,(f=1 → i∉(r.map loc).head?) → (f=6 → i∉(l.map loc).head?) →
        read t.heap i f=read s.heap i f := by
  let pts := l.head?.toList++core++r.head?.toList
  let primary := roof.samples.map Prod.fst
  obtain ⟨a,scan,szA,grow,wing,⟨st,len⟩,oldHead,ports⟩ := stitch_scan s loc w roof nil_ zero
  obtain ⟨trim⟩ := trim_rows st.result l c r (st.outputValue.trans split)
  let secondary := st.inputs.map Prod.fst
  let mid := trim.middle.map Prod.fst
  let waste := garbage secondary mid.reverse
  have original (p : Point) (pm : p∈l++r) := (w.coordinates p pm).live
  obtain ⟨b,sew,patched,⟨newChain,eq⟩,tip,held⟩ := scanned_wire a wing original st trim
    ((ports _ (by decide)).trans nil_) ((ports _ (by decide)).trans zero)
  have szB : b.size=a.size := by change b.heap.keys.card=a.heap.keys.card;rw [patched,edits_keys]
  obtain ⟨v,rm2,erased,⟨next,same⟩,dead,kept⟩ := reclaim_stitch a b st trim newChain eq original patched tip
    ((held 149 (by decide)).trans st.inputPort)
    ((held 5 (by decide)).trans ((ports 5 (by decide)).trans nil_))
    ((held 19 (by decide)).trans ((ports 19 (by decide)).trans zero))
  have plen : primary.length=raw.length := by simpa only [primary,List.length_map,List.length_reverse] using congrArg List.length roof.inputValue
  have slen : secondary.length=pts.length := (List.length_map ..).trans len
  have mlen : mid.length=c.length := by simpa only [mid,List.length_map] using congrArg List.length trim.core
  have rawLive : ∀i∈primary,i∈s.heap.keys := roof.inputList.live
  have after (i : ℕ) (mem : i∈primary) (f : Fin 9) (safe : f=7) : read v.heap i f=read s.heap i f := by
    subst f
    rw [erased,erase_read (fun hit => dead i hit (rawLive i mem)),patched]
    exact (stitch_frame _ _ _ _ i 7 (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction)).trans (grow.2 _ (rawLive i mem) _)
  have firstThread : Links v.heap 7 primary .nil := roof.inputList.links.copy (fun i m => after i m 7 rfl)
  have port (j : Reg) (low : j.val<143) : v.reg j=s.reg j := (kept j (by omega)).trans ((held j (by omega)).trans (ports j low))
  obtain ⟨t,rm1,final_,_,remaining⟩ := reclaim_rows v 144 false primary [] .nil (List.nil_sublist _) firstThread trivial roof.unique
    (fun _ _ => by simp) (((kept _ (by decide)).trans ((held _ (by decide)).trans oldHead)).trans (next_sample _).symm)
    rfl ((port _ (by decide)).trans nil_) ((port _ (by decide)).trans zero)
  have empty : garbage primary []=primary := by simp [garbage]
  rw [empty] at final_
  have clear (i : ℕ) (mem : i∈l.reverse.map loc++next.middle.map Prod.fst++r.map loc) : i∉primary := by
    intro bad
    rcases List.mem_append.mp mem with front|right
    · rcases List.mem_append.mp front with left|middle
      · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp left
        exact roof.private_ (loc p) bad (old p (List.mem_append_left _ (List.mem_reverse.mp pm)))
      · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp middle
        exact next.private_ p pm (rawLive _ bad)
    · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp right
      exact roof.private_ (loc p) bad (old p (List.mem_append_right _ pm))
  obtain ⟨result,_⟩ := next.copy (fun i m f => final_ ▸ erase_read (clear i m) f)
  have liveB (i : ℕ) (mem : i∈waste) : i∈b.heap.keys := by
    rw [patched,edits_keys]
    exact st.inputList.live i (List.mem_filter.mp mem).1
  have liveV (i : ℕ) (mem : i∈primary) : i∈v.heap.keys := by
    rw [erased,eraseAll_keys,patched,edits_keys]
    exact Finset.mem_sdiff.mpr ⟨grow.1 (rawLive i mem),fun hit => dead i (List.mem_toFinset.mp hit) (rawLive i mem)⟩
  have sub := (List.sublist_append_right trim.leftClone.toList trim.middle).trans (List.sublist_append_left _ trim.rightClone.toList)
  have sorted : mid.reverse.Sublist secondary := by
    have inside : trim.middle.Sublist st.result := by
      conv => rhs; rw [trim.split]
      exact sub
    have all_ := inside.trans st.ordered
    simpa only [mid,secondary,List.map_reverse,List.reverse_reverse] using (all_.map Prod.fst).reverse
  have freed := garbage_length st.unique sorted
  have disposal := reclaimed_space waste (st.unique.filter _) liveB
  have release := reclaimed_space primary roof.unique liveV
  have sV : v.size+waste.length=b.size := by
    change v.heap.keys.card+waste.length=b.heap.keys.card
    rw [erased];exact disposal
  have sT : t.size+primary.length=v.size := by
    change t.heap.keys.card+primary.length=v.heap.keys.card
    rw [final_];exact release
  rw [List.length_reverse] at freed
  change waste.length+mid.length=secondary.length at freed
  change a.size=s.size+pts.length at szA
  have executions := Routine.seq_runs 5 scan (Routine.seq_runs 5 sew (Routine.seq_runs 5 rm2 rm1))
  refine ⟨t,executions.mono ?_ (by change max (s.size+pts.length) (max a.size (max b.size v.size))≤s.size+pts.length;omega),by omega,⟨result⟩,
    fun j low => (remaining j (by omega)).trans (port j low),
    ⟨(remaining _ (by decide)).trans ((kept _ (by decide)).trans ((held _ (by decide)).trans wing.leftHead)),
     (remaining _ (by decide)).trans ((kept _ (by decide)).trans ((held _ (by decide)).trans wing.rightHead))⟩,?_⟩
  · change stitchWork core.length+1+(joinWork c.length+1+(passWork 149 true secondary.length+1+passWork 144 false primary.length))≤_
    rw [slen,plen];rfl
  intro i base_ live f right left
  have notFirst : i∉primary := fun m => roof.private_ i m base_
  have notSecond : i∉waste := fun m => dead i m live
  have notMiddle : i∉trim.middle.map Prod.fst := by
    rw [←eq]
    intro m
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp m
    exact newChain.private_ x xm live
  rw [final_,erase_read notFirst,erased,erase_read notSecond,patched]
  exact (stitch_frame _ _ _ _ i f
    (fun hit m => (List.mem_append.mp m).elim notMiddle (fun a => right hit (Option.mem_toList.mp a)))
    (fun hit m => (List.mem_append.mp m).elim (fun a => left hit (Option.mem_toList.mp a)) notMiddle)
    (fun _ => notMiddle)).trans (grow.2 i live f)

theorem finish_window (s : Mem) {base raw core l c r loc} (w : WingPorts s l r loc) (roof : LocalRoof s raw core base)
    (old : ∀p∈l++r,loc p∈base) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (split : (Scan.build (l.head?.toList++core++r.head?.toList)).1=l.head?.toList++c++r.head?.toList) :
    let second := (l.head?.toList++core++r.head?.toList).length
    ∃t,finishWindow.Runs s t (finishWork core.length c.length second raw.length) (s.size+second) ∧
      t.size+raw.length=s.size+c.length ∧ Nonempty (JoinedChain t s.heap.keys l c r loc) ∧
      ∀j : Reg,j.val<143 → t.reg j=s.reg j := by
  obtain ⟨t,run,cost,chain,ports,_⟩ := finish_window_frame s w roof old nil_ zero split
  exact ⟨t,run,cost,chain,ports⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
