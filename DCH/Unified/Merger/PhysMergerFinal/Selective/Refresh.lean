module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Pair
public import DCH.Unified.Merger.SpineBack.NoAlloc
import Mathlib.Tactic

/-! Rebuild the spine using the selective passes. No lane traversal on a lower region is charged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

def refresh : Routine R_refresh 10 :=
  Banks.join Wipe.both (Banks.join firstCode both (Fin.castAdd 35 20)) 8

open Fixed in
theorem inPlace : Fixed.InPlace refresh := by
  have wipe : InPlace Wipe.loop := loop (micro rfl)
  have owner : InPlace ownerCode := loop (micro rfl)
  have cut : InPlace cutCode := loop (micro rfl)
  have splice : InPlace spliceCode := join (direction _) (direction _)
  have test (b) : InPlace (Pin.test b) := seq (micro rfl) (bank (script _ _))
  have tick : InPlace Pin.tick :=
    branch (micro rfl) (seq (test true) (branch (seq (test false) (seq (micro rfl) (micro rfl))) (micro rfl)))
  have pins (b) : InPlace (sweep b) :=
    loop (seq (micro rfl) (branch (micro rfl)
      (branch (micro rfl) (seq (micro rfl) (seq tick (micro rfl))))))
  exact join (join wipe wipe) (join (join (join splice owner) (join cut cut)) (join (pins _) (pins _)))

def Bounded (x : Data) (w : SpineBack.Window) (I : Inputs) (G : Finset Point) :=
  ∀ᶠ τ in levels, ∀ d, bill x τ (Axis.columns τ (painted τ I G) x)
    d w.sites.mid ≤ 10000 * w.sites.mid.length

def visits (w : SpineBack.Window) :=
  (w.cuts false).mid.length + (w.cuts true).mid.length +
    (w.dirty false).length + (w.dirty true).length + w.sites.mid.length

def workAt (s : ℕ) (w : SpineBack.Window) :=
  Wipe.cost w.dirty + 1 + (w.firstCost + 1 + (s*(20000*w.sites.mid.length)+5))

def widthAt (s : ℕ) := 400 + s * 20000
abbrev width := widthAt speed
abbrev work := workAt speed

private theorem calc_bound (s l r v u n z : ℕ) (sz : z ≤ n + 2) :
    (24*l+1+1+(24*r+1))+1+(
    11+1+(66*z+1)+1+(32*v+1+1+(32*u+1))+1+
      (s*(20000*n)+5)) + 1 ≤ (400+s*20000) * (1+(v+u+l+r+n)) := by
  have bound := Nat.mul_le_mul_left (s*20000) (show n ≤ 1 + (v+u+l+r+n) by omega)
  rw [Nat.mul_assoc] at bound
  rw [Nat.add_mul]
  omega

theorem linearAt (s : ℕ) (w : SpineBack.Window) : workAt s w + 1 ≤ widthAt s * (1+visits w) :=
  calc_bound s _ _ _ _ _ _ w.size

theorem linear (w : SpineBack.Window) : work w + 1 ≤ width * (1+visits w) := linearAt speed w

theorem refresh_runs (live : LiveGraph x r base g tab) (logic : Logical x I G u)
    (entry : Incoming x tab w I G r g h) (sp : Split k h f)
    (start : Starts x w I G) (local_ : Local x w I G) (cheap : Bounded x w I G) :
    ∃ t j, refresh.Runs ⟨args w,k⟩ t (work w) k.keys.card ∧ Split t.heap j f ∧
      SpineOverlay x g j ∧ j.lookup r = some (headerRow x) ∧ j.keys = h.keys := by
  obtain ⟨u,wipe,p⟩ := Wipe.both_runs entry.paths sp
  have a := entry.normalized
  obtain ⟨y,b,first,part,pub⟩ := publish live logic.bare a p
  have levels_ := ((models logic).and (Compare.uniform x)).and a.pins
  obtain ⟨τ,⟨⟨m,test⟩,_⟩,active,bound⟩ := (levels_.and (start.and cheap)).exists
  obtain ⟨t,j,go,out,done_⟩ := both_runs live m test a pub part active
  have second := (Banks.runs (Fin.castAdd 35 20) first go).mono le_rfl
    (max_le le_rfl first.output_size)
  have time : pairCost x τ (Axis.columns τ (painted τ I G) x) w.sites.mid ≤
      speed*(20000*w.sites.mid.length)+5 := by
    unfold pairCost ticks
    have b := Nat.mul_le_mul_left speed (Nat.add_le_add (bound false) (bound true))
    rw [Nat.mul_add,←Nat.add_mul,show 10000+10000 = (20000:ℕ) from rfl] at b
    omega
  refine ⟨_,j,(Banks.runs 8 wipe second).mono
    (Nat.add_le_add_left (Nat.add_le_add_left time _) _) (max_le le_rfl wipe.output_size),out,
    ⟨done_.toMask,m.shape.nonempty,m.shape.streams,done_.links,done_.ends,done_.caches,?_⟩,
    done_.header,(done_.keys.trans a.keys.symm).trans Wipe.keys⟩
  filter_upwards [levels_,a.support,start,local_] with σ facts assigned init_ scope A ca
  obtain ⟨⟨model,ok⟩,frame⟩ := facts
  obtain rfl := Axis.same_input_before ca.bare model.cert
  obtain ⟨v,z,run,p,res⟩ := both_runs live model ok a pub part init_
  have eq : t = v := by
    obtain ⟨_,e,l,_⟩ := go.call
    obtain ⟨_,d,r,_⟩ := run.call
    exact e.symm.trans ((congrArg both.memory (l.unique r).1).trans d)
  subst v
  obtain rfl := DisjointCoreBack.sameCore out p
  exact ⟨_,model.shape.order,model.shape.bounds,
    pinned live.graph model.cert model.pad model.shape frame res scope a.order,
    ownerLinks live logic.bare model res.owners,res.assign assigned⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective
