module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueSides
public import DCH.Unified.Merger.DisjointCoreWindow.WindowAllowance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}
open SideQueue

def replacementSides : Routine R_win 10 := .seq (win 8) replacementClip queueSides

structure ReplacementSides (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b : Bool) (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (s t : Store R_win 10) : Prop where
  clipped : ReplacementOutput r I J K G b xs f x data a lo hi s
  names : LaneNames I J G b false p xs u u' x a lo hi t.heap
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  activateSide : ∀ d, ∃ w, (activate d).Runs t w 33 t.size ∧ w.heap = t.heap ∧ Active t w zs d
  result : ∃ core g saved gone, Split t.heap g (retained x a ∪ (saved ∪ f)) ∧
    (retained x a).Disjoint (saved ∪ f) ∧ saved.Disjoint f ∧ Routed x s t core g zs ∧
    MarkedLanes x data r b a I J K G gone {s with heap := t.heap} g ∧
    (∀ d, ∀ q ∈ side zs d, ClosedSite x g q) ∧
    (∀ d, ∀ q ∈ data.archive d, ClosedSite x g q) ∧
    Chains g (exteriorIds s x) ∧ (∀ c ∈ gone, c.addr ∉ t.heap) ∧
    (∃ es τ A B, SavedTape saved (t.reg (win 19)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected) ∧
    ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset

theorem replacementSides_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t v x data a lo hi zs u', replacementSides.Runs s t
      (60305 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      ReplacementSides r I J K G b p xs u u' f x data a lo hi zs v t := by
  obtain ⟨v,x,data,a,lo,hi,first,⟨u',names⟩,out⟩ := replacementClip_runs rep fixed edit part cur root input
  obtain ⟨_,_,saved,core,gone,sp,dis,apart,_,clip,lanes,paths,queue,⟨_,graph,contents⟩,
    ⟨τ,A,B,pad,cert,snap⟩,_,_,_,exact_⟩ := out.result
  obtain ⟨es,tape,covers⟩ := snap.covers graph pad cert out.near
  obtain ⟨t,g,zs,last,after,routed⟩ := queueSides_runs queue sp graph
  have moved := contents.rewire graph routed.log routed.order
  have ext (d) (q) (m : q ∈ data.archive d) : ClosedSite x g q := by
    rw [lanes.archives] at m
    have sub := (List.mem_filter.mp m).1
    apply moved.closed graph
    cases d <;> simp [Data.both,sub]
  have keys : t.heap.keys = v.heap.keys := by
    simp only [after.eq,sp.eq,Finmap.keys_union,routed.log.keys]
  have mem (i) : i ∈ t.heap ↔ i ∈ v.heap := by rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
  obtain ⟨l,r',vs,old,pts,locs,src,fresh,low⟩ := names.edit
  exact ⟨t,v,x,data,a,lo,hi,zs,u',(Routine.seq_runs (win 8) first last).mono
    (by omega) (max_le le_rfl first.output_size),out,⟨fun q m ne =>
    (names.survivor q m ne).imp_right (mem _).mpr,names.lowered,names.other,
    l,r',vs,old,pts,fun q m => (mem _).mpr (locs q m),src,fresh,low⟩,
    ⟨routed.hull.1.trans out.hull.1,routed.hull.2.trans out.hull.2⟩,
    activate_runs routed.heads,core,g,saved,gone,after,apart,dis,routed,
    marked_rewired routed.log routed.order graph sp after lanes,
    fun _ _ m => moved.queued graph routed.order m,ext,
    routed.log.archives routed.order paths,fun c mc m => clip.released c mc ((mem _).mp m),
    ⟨es,τ,A,B,by rw [routed.saved];exact tape,pad,cert,covers⟩,exact_⟩

theorem ReplacementSides.payment {u' : Name} {data : Data} {zs ys : List SiteData} {n work : ℕ}
    (out : ReplacementSides r I J K G b p xs u u' f x data a lo hi zs s t)
    (pay : PacketPayment zs ys n work) (units : n ≤ 1+xs.length) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve (side ys false) + archiveReserve (side ys true) ≤
        x.reserve + C_win_res * (1+xs.length) := by
  obtain ⟨_,_,_,_,_,_,_,routed,lanes,_⟩ := out.result
  rw [lanes.archives,lanes.archives]
  apply pay.window units
  have balance := routed.reserve
  rw [Nat.add_assoc _ (archiveReserve (side zs false)),side_reserve] at balance
  exact balance

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
