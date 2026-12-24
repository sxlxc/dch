module
public import DCH.Unified.Merger.DisjointCoreWindow.DemotionSides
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
variable {flip : Bool} {u' : Name} {data : Data} {zs : List SiteData}

def editSidesRoutine (flip : Bool) : Routine R_win 10 :=
  if flip then demotionSides else replacementSides

def EditSides (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b flip : Bool) (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (s t : Store R_win 10) : Prop :=
  if flip then u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs s t
  else ReplacementSides r I J K G b p xs u u' f x data a lo hi zs s t

theorem editSidesRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t v x data a lo hi zs u', (editSidesRoutine flip).Runs s t
      (60305 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t := by
  cases flip
  · exact replacementSides_runs rep fixed edit part cur root input
  obtain ⟨t,v,x,data,a,lo,hi,zs,run,res⟩ := demotionSides_runs rep fixed edit part cur root input
  have len : xs.length = 1 := by cases edit;rfl
  exact ⟨t,v,x,data,a,lo,hi,zs,u,run.mono (by rw [len,Nat.one_mul];omega) (by omega),rfl,res⟩

def kept (flip : Bool) (x : Data) (a : Anchors) : Heap := if flip then ∅ else retained x a

structure RoutedEdit (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b flip : Bool) (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (s t : Store R_win 10) : Prop where
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  owners : AllOwners x b a lo hi (packet flip b xs)
  selection : ∀ i, selected s i ↔ relevant x lo a.pivot hi i
  near : DisjointCoreFront.Neighbors x b a lo hi
  oriented : OrientedHits data
  paths : ∀ d, (data.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ q ∈ data.lane d, Live t.heap q
  exact : ∀ᶠ τ in levels, ∀ d, Geometry τ (painted τ I K) (painted τ J G) x data d ∧
    (data.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ data d
  archives : ∀ d, data.archive d = exterior s (x.archive d)
  result : ∃ core g saved gone, Split t.heap g (kept flip x a ∪ (saved ∪ f)) ∧
    (kept flip x a).Disjoint (saved ∪ f) ∧ saved.Disjoint f ∧ Routed x s t core g zs ∧
    Indices x b flip a r gone {s with heap := t.heap} g ∧ (∀ d, Deck g r d (data.cuts d)) ∧
    (∀ d, ∀ q ∈ side zs d, ClosedSite x g q) ∧ (∀ d, ∀ q ∈ data.archive d, ClosedSite x g q) ∧
    Chains g (exteriorIds s x) ∧ (∀ c ∈ gone, c.addr ∉ t.heap) ∧
    (∃ es τ A B, SavedTape saved (t.reg (win 19)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected) ∧
    ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset

theorem EditSides.routed (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs s t) :
    RoutedEdit r I J K G b flip p xs u u' f x data a lo hi zs s t := by
  cases flip
  · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at out
    obtain ⟨_,_,_,_,sp,sep,dis,route,lanes,sites,ext,chains,free,tape,eq⟩ := out.result
    exact ⟨out.names,out.hull,out.clipped.owners,out.clipped.selection,out.clipped.near,
      lanes.oriented,lanes.paths,lanes.exact,lanes.archives,_,_,_,_,sp,sep,dis,route,
      lanes.indices,lanes.cuts,sites,ext,chains,free,tape,eq⟩
  obtain ⟨rfl,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs s t := out
  obtain ⟨_,_,_,sp,dis,route,lanes,sites,ext,chains,tape,eq⟩ := dem.result
  refine ⟨dem.names,dem.hull,dem.owners,dem.selection,dem.near,lanes.oriented,lanes.paths,
    lanes.exact,lanes.archives,_,_,_,∅,?_,Finmap.disjoint_empty _,dis,route,lanes.indices,
    lanes.cuts,sites,ext,chains,by simp,tape,eq.mono fun _ h => h.symm⟩
  rw [kept,ite_eq_left rfl,Finmap.empty_union];exact sp

theorem RoutedEdit.payment {ys : List SiteData} {n work : ℕ}
    (out : RoutedEdit r I J K G b flip p xs u u' f x data a lo hi zs s t)
    (pay : PacketPayment zs ys n work) (units : n ≤ 1+xs.length) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve (side ys false) + archiveReserve (side ys true) ≤
        x.reserve + C_win_res * (1+xs.length) := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.result
  rw [out.archives,out.archives]
  apply pay.window units
  have balance := route.reserve
  rw [Nat.add_assoc _ (archiveReserve (side zs false)),side_reserve] at balance
  exact balance

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
