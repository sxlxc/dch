module

public import DCH.Hull.ChartSlotOwnerPinSoloComplete
import Mathlib.Tactic

/-! The three scans and report writer are paid on the same packed run. Hidden-point credit pays for promoted rows and the epoch budget pays for the retired chunk. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}

def credit (I : Merger.Inputs) := 1303*(I.left.length+I.right.length-I.visible.length)

theorem Trip.prices (run : Trip big at_ g book next s t K) (small : Short v p live) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let n := (report S T side p).length
    let old := (prior v p live).length
    let cur := (changed v p big live).length
    let price := 35*old+189*cur+1114*n+48*j+2299
    let peak := old+8*n+5*cur+2
    price+credit I' ≤ credit I+496*j+3195 ∧ peak≤12*j+13*n+26 := by
  obtain ⟨a,b,_,_,result,_⟩ := run.path
  obtain ⟨l,xs,r,q,sl,_,_⟩ := result.written
  obtain ⟨before,eq⟩ := sl.was
  have bound : (prior v p live).length<2*rankBudget j := small
  have old : (prior v p live).length=l.length+1+r.length := by
    have h : before.cells.map Merger.Physical.Cell.point=prior v p live := before.hull.points
    rw [←h,eq,List.length_map,List.length_append,List.length_cons];omega
  have change : (changed v p big live).length=l.length+(report S T side p).length+r.length := by
    unfold changed
    rw [←sl.labels,←sl.points,List.length_map,List.length_map,List.length_append,List.length_append]
  obtain ⟨_,_,res,_⟩ := result.before
  obtain ⟨_,_,_,_,ok,_⟩ := res.actual
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r₀,_⟩ := ok.path.records
  let m₀ := Join.model r₀.issued at_.outside
  have lower : inputsAt false S T=m₀.input := r₀.issued.input
  have spent : credit (inputsAt false S T)=1303*(report S T side p).length ∧
      credit ((inputsAt false S T).replace side p [])=0 := by
    dsimp only [report]
    have replacement : m₀.input.replace side p []=m₀.output := m₀.replacement
    rw [lower,replacement,m₀.report]
    have prior := Join.spent m₀
    unfold Join.potential at prior
    unfold credit;omega
  have size : rankBudget j≤j+2 := by unfold rankBudget;have := Nat.div_le_self (j+1) (degreeLog j);omega
  dsimp only
  omega

theorem Trip.rewrites (run : Trip big at_ g book next s t K) :
    ∃xs,Planted g xs (.ptr (db.addr (Slot.target v p live))) book next ∧
      xs.map Merger.Physical.Cell.point=report S T side p := by
  obtain ⟨_,_,_,_,out,_⟩ := run.path
  obtain ⟨_,xs,_,_,sl,written,_⟩ := out.written
  rw [sl.slot] at written
  exact ⟨xs,written,sl.points⟩

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
