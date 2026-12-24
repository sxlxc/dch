module
public import DCH.Unified.Merger.SpineBack.WipeRun
public import DCH.Unified.Merger.SpineBack.OwnerResult
public import DCH.Unified.Merger.SpineBack.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Extract ArchivePath

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}


structure Window where
  sites : Slice SiteData
  cuts : Bool → Slice Loc
  clipped : Bool → List Loc
  stop : Bool → List Loc
  dirty : Bool → List Loc
  limit : Bool → Word
  distinct : ∀ d, (dirty d).Nodup
  localPins : ∀ d, dirty d ⊆ clipped d ++ (cuts d).mid

namespace Window
variable (w : Window)

def touched := w.dirty false ++ w.dirty true
def clean (h : Heap) := Wipe.wipe h w.touched
def routes (h : Heap) := ∀ d, Wipe.Route h (w.dirty d) (w.limit d)

theorem length (d : Bool) :
    (w.dirty d).length ≤ (w.clipped d).length + (w.cuts d).mid.length := by
  rw [←List.length_append]
  exact List.Nodup.length_le_of_subset (w.distinct d) (w.localPins d)

def left := w.sites.pre.map SiteData.addr
def fresh := w.sites.mid.map SiteData.addr
def right := w.sites.post.map SiteData.addr

def band : Slice SiteData :=
  ⟨w.sites.pre.dropLast,w.sites.pre.getLast?.toList ++ w.sites.mid ++ w.sites.post.head?.toList,
    w.sites.post.tail⟩

theorem full : w.band.full = w.sites.full := by
  have a (l : List SiteData) : l.dropLast ++ l.getLast?.toList = l := by
    cases l with
    | nil => rfl
    | cons v vs => rw [List.getLast?_eq_some_getLast (by simp),Option.toList_some,List.dropLast_append_getLast]
  have b (l : List SiteData) : l.head?.toList ++ l.tail = l := by cases l <;> rfl
  simp only [band,Slice.full,List.append_assoc,b]
  rw [←List.append_assoc,a]

theorem size : w.band.mid.length ≤ w.sites.mid.length + 2 := by
  have a (o : Option SiteData) : o.toList.length ≤ 1 := by cases o <;> simp
  simp only [band,List.length_append]
  have := a w.sites.pre.getLast?
  have := a w.sites.post.head?
  omega

def pinArgs (d : Bool) : Fin 35 → Word :=
  fun i => if i = 16 then Ends.first (w.stop d)
    else if i = 18 then Ends.first (w.clipped d ++ w.stop d)
    else if i = 19 then ptr (w.band.mid ++ w.band.post)
    else if i = 21 then ptr w.band.post else .nil

def pinCost (d : Bool) := timePins ((w.clipped d).length + w.band.mid.length)

theorem cursor (d : Bool) (k : Heap) :
    AtPins ⟨w.pinArgs d,k⟩ (w.clipped d) (w.stop d) w.band.mid w.band.post :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Window

open Overlay Historical Set
def PinFrame (x : Data) (w : Window) (τ : Params) (A : Inputs) (c : Columns) (h : Heap) :=
  ∀ d : Bool, ∀ P : History.Pair τ (A.side (!d)).toFinset (A.side d).toFinset
      (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d),
    ∀ v ∈ x.lane d, PinnedVertex τ A x d v →
      (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
      (v.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) →
      ∀ z ∈ spine x, (v.eval τ).1 ∈ Ico (c.lo z) (c.hi z) →
        (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨
        (v ∉ w.clipped d ∧ Extract.Pin h v (.ptr z.addr))

structure Exterior (x : Data) (tab : IncidentTable) (w : Window) (I : Inputs) (G : Finset Point)
    (h : Heap) : Prop where
  order : spine x = w.sites.full
  lanes : ∀ d, x.lane d = (w.cuts d).full
  paths : ∀ d, Track x d (w.clipped d) (w.stop d)
  owners : OwnerFrame x tab h w.band.mid
  ends : ∀ d, CutFrame x d (w.cuts d).mid h
  caches : Pin.Caches x h
  support : Supported x I G h
  pins : ∀ᶠ t in levels, PinFrame x w t (painted t I G) (Axis.columns t (painted t I G) x) h

structure Ready (x : Data) (tab : IncidentTable) (w : Window) (I : Inputs) (G : Finset Point)
    (r : ℕ) (g h : Heap) : Prop extends Exterior x tab w I G h, Mask g h (schedule x) where
  header : h.lookup r = some (headerRow x)
  outer : line h (w.left ++ w.right)
  inner : line h w.fresh

/-- The locally visited caches may still contain addresses of retired sites. -/
structure Incoming (x : Data) (tab : IncidentTable) (w : Window) (I : Inputs) (G : Finset Point)
    (r : ℕ) (g h : Heap) : Prop where
  paths : w.routes h
  normalized : Ready x tab w I G r g (w.clean h)

end DCH.Unified.Merger.SpineBack
