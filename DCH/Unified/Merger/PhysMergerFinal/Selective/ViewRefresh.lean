module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Refresh
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewPair
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Pair
public import DCH.Unified.Merger.SpineBack.NoAlloc
import Mathlib.Tactic

/-! Rebuild the spine using the selective passes. No lane traversal on a lower region is charged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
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
  have tick : InPlace Pin.tickMasked :=
    branch (micro rfl) (seq (test true) (branch (seq (test false) (seq (micro rfl) (micro rfl))) (micro rfl)))
  have pins (b) : InPlace (sweep b) :=
    loop (seq (micro rfl) (branch (micro rfl)
      (branch (micro rfl) (seq (micro rfl) (seq tick (micro rfl))))))
  exact join (join wipe wipe) (join (join (join splice owner) (join cut cut)) (join (pins _) (pins _)))

theorem refresh_runs (live : ViewGraph x r base g tab) (logic : BareLogical x I G u)
    (entry : Incoming x tab w I G r g h) (sp : Split k h f)
    (start : Starts x w I G) (local_ : Local x w I G) (cheap : Bounded x w I G)
    (cuts : ∀ d, ∀ v ∈ (w.cuts d).mid, ¬scalarTag g v.addr)
    (limits : ∀ d, Direct x g (w.limit d))
    (reset : ∀ z ∈ w.sites.mid, z.hi.kind = .equality → z.hi.vertex.addr ∈ x.all.map Loc.addr → ¬scalarTag g z.hi.vertex.addr) :
    ∃ t j, refresh.Runs ⟨args w,k⟩ t (work w) k.keys.card ∧ Split t.heap j f ∧
      SpineOverlay x g j ∧ j.lookup r = some (headerRow x) ∧ j.keys = h.keys := by
  obtain ⟨u,wipe,p⟩ := Wipe.both_runs entry.paths sp
  have a := entry.normalized
  obtain ⟨y,b,first,part,pub⟩ := publishView live logic a p cuts
  have levels_ := ((models_before logic).and (Compare.uniform x)).and a.pins
  obtain ⟨τ,⟨⟨m,test⟩,_⟩,active,bound⟩ := (levels_.and (start.and cheap)).exists
  obtain ⟨t,j,go,out,done_⟩ := both_runs live m test a pub part active limits reset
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
  obtain ⟨v,z,run,p,res⟩ := both_runs live model ok a pub part init_ limits reset
  have eq : t = v := by
    obtain ⟨_,e,l,_⟩ := go.call
    obtain ⟨_,d,r,_⟩ := run.call
    exact e.symm.trans ((congrArg both.memory (l.unique r).1).trans d)
  subst v
  obtain rfl := DisjointCoreBack.sameCore out p
  exact ⟨_,model.shape.order,model.shape.bounds,
    pinned live.graph model.cert model.pad model.shape frame res scope a.order,
    ownerLinks live.origin.choose_spec.1 logic model res.owners,res.assign assigned⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
