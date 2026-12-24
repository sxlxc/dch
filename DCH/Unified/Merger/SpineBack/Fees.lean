module
public import DCH.Unified.Merger.SpineBack.Locality
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack MergerReplace

/-- Reserve a share of each input and consumed-origin allowance for the
new cells. The same tree trace and the same two sets pay all phases. -/
structure SpineFees (I J : Inputs) (L : List Point) (x y : Data)
    (front phase n scale : ℕ) extends Fees I J L x y front phase n where
  fixed : prior + localRate scale * (1+locality) + backRate*(2+locality) + cap*base ≤ basePrice
  variableCost : priorPer + localRate scale * multiplicity + backRate*multiplicity + cap*per ≤
    4096*(unitPrice+rate_sp*treeRate)

/-- Charge the fresh spine to the slots already counted by the site splicer.
A plain address can occur at most once, even when a slab touches both lanes. -/
theorem chargeSites {x r base g tab} {w : Window} {p : Plan} {qs rs}
    (live : LiveGraph x r base g tab) (order : spine x = w.sites.full)
    (mem : w.fresh ⊆ (p.west.fresh ++ p.east.fresh).map SiteData.addr) :
    w.sites.mid.length ≤ p.units qs rs := by
  have nd := unique live
  simp only [Extract.addresses,order,Slice.full,List.map_append,List.nodup_append] at nd
  have len := List.Nodup.length_le_of_subset nd.2.1.1 mem
  simp only [List.length_map,List.length_append] at len
  unfold Plan.units Plan.count
  omega

theorem account {w s v a b f t ops x y n m : ℕ}
    (other : f+t ≤ ops+(x*n+y*m)) (fresh : v ≤ a*n+b*m) (cost : w+1 ≤ s*(n+v)) :
    f+(t+(w+1)) ≤ ops+((x+s*(1+a))*n+(y+s*b)*m) := by
  have le := cost.trans (Nat.mul_le_mul_left s (Nat.add_le_add_left fresh n))
  rw [←Nat.add_assoc] at le
  rw [Nat.add_mul x,Nat.add_mul y,Nat.mul_assoc s,Nat.mul_assoc s,Nat.add_mul 1,Nat.one_mul]
  rw [Nat.mul_add] at le
  omega

def SpineFees.includeRefresh {I J L x y front phase n scale}
    (a : SpineFees I J L x y front phase n scale) {w : Window}
    (count : w.sites.mid.length ≤ n)
    (cost : w.work+1 ≤ localRate scale * (units I J L + w.sites.mid.length)) :
    Fees I J L x y front (phase+(w.work+1)) n :=
  { a.toFees with
    prior := a.prior + localRate scale * (1+a.locality)
    priorPer := a.priorPer + localRate scale * a.multiplicity
    other := account a.other (count.trans a.cover) cost
    packet := a.fixed
    room := a.variableCost }

def C_spine_back := 16*C_back

theorem flipUnits (I : Inputs) (q : Point) : units I I [q] = 2 := by
  have empty : I.report I = [] := by
    rw [Inputs.report,List.filter_eq_nil_iff]
    intro x m
    simp [m]
  simp [units,empty]

theorem refreshLocal_runs {x y : Data} {r front phase n scale : ℕ} {base g h k f : Heap}
    {I J G L w p tab u} (live : LiveGraph y r base g tab) (logic : Logical y J G u)
    (a : Incoming y tab w J G r g h) (sp : Split k h f) (loc : Locality y w I J G L p scale)
    (fees : SpineFees I J L x y front phase n scale) :
    ∃ t j, refreshSpineRoutine.Runs ⟨w.args,k⟩ t w.work k.keys.card ∧ Split t.heap j f ∧
      SpineOverlay y g j ∧ j.lookup r = some (headerRow y) ∧ j.keys = h.keys ∧
      w.work+1 ≤ basePrice * (1+L.length+(I.report J).length+w.sites.mid.length) := by
  obtain ⟨t,j,run,part,ov,hdr,keys,_⟩ := refreshSpine_runs live logic a sp
  have bound : localRate scale ≤ localRate scale * (1+fees.locality) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have := fees.fixed
  exact ⟨t,j,run,part,ov,hdr,keys,(localWork loc logic a.normalized.paths).trans
    (Nat.mul_le_mul_right _ (by omega))⟩

end DCH.Unified.Merger.SpineBack
