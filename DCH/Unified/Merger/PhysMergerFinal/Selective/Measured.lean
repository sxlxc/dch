module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewRefresh
import Mathlib.Tactic

/-! A refresh before density is restored. The measured running time is
bounded by the two column sweeps at every sufficiently small perturbation. -/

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

private theorem minimum_at {P : Params → Prop} (cost : Params → ℕ)
    (ok : ∀ᶠ τ in levels, P τ) :
    ∃ τ, P τ ∧ ∀ᶠ σ in levels, cost τ ≤ cost σ := by
  obtain ⟨τ,a⟩ := ok.exists
  have ex : ∃ n, ∃ σ, P σ ∧ cost σ = n := ⟨_,_,a,rfl⟩
  obtain ⟨t,m,eq⟩ := Nat.find_spec ex
  refine ⟨_,m,ok.mono fun z mz => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨z,mz,rfl⟩

def charge (x : Data) (w : SpineBack.Window) (A : Inputs) (τ : Params) :=
  Wipe.cost w.dirty + 1 + (w.firstCost + 1 +
    pairCost x τ (Axis.columns τ A x) w.sites.mid)

theorem measured_runs (live : ViewGraph x r base g tab) (logic : BareLogical x I G u)
    (entry : Incoming x tab w I G r g h) (sp : Split k h f)
    (start : Starts x w I G) (local_ : Local x w I G)
    (cuts : ∀ d, ∀ v ∈ (w.cuts d).mid, ¬scalarTag g v.addr)
    (limits : ∀ d, Direct x g (w.limit d))
    (reset : ∀ z ∈ w.sites.mid, z.hi.kind = .equality → z.hi.vertex.addr ∈ x.all.map Loc.addr → ¬scalarTag g z.hi.vertex.addr) :
    ∃ n t j, Visible.refresh.Runs ⟨args w,k⟩ t n k.keys.card ∧ Split t.heap j f ∧
      SpineOverlay x g j ∧ j.lookup r = some (headerRow x) ∧ j.keys = h.keys ∧
      ∀ᶠ τ in levels, Geometry τ (painted τ I G) x j (Axis.columns τ (painted τ I G) x) ∧
        n ≤ charge x w (painted τ I G) τ := by
  obtain ⟨u,wipe,p⟩ := Wipe.both_runs entry.paths sp
  have a := entry.normalized
  obtain ⟨y,b,first,part,pub⟩ := publishView live logic a p cuts
  have levels_ := ((models_before logic).and (Compare.uniform x)).and a.pins
  obtain ⟨τ,⟨⟨⟨m,test⟩,_⟩,active⟩,best⟩ :=
    minimum_at (fun σ => charge x w (painted σ I G) σ) (levels_.and start)
  obtain ⟨t,j,go,out,done_⟩ := both_runs live m test a pub part active limits reset
  have second := (Banks.runs (Fin.castAdd 35 20) first go).mono le_rfl
    (max_le le_rfl first.output_size)
  have geo : ∀ᶠ σ in levels, Geometry σ (painted σ I G) x j (Axis.columns σ (painted σ I G) x) := by
    filter_upwards [levels_,a.support,start,local_] with σ facts assigned init_ scope
    obtain ⟨⟨model,ok⟩,frame⟩ := facts
    obtain ⟨v,z,run,p,res⟩ := both_runs live model ok a pub part init_ limits reset
    have eq : t = v := by
      obtain ⟨_,e,l,_⟩ := go.call
      obtain ⟨_,d,r,_⟩ := run.call
      exact e.symm.trans ((congrArg both.memory (l.unique r).1).trans d)
    subst v
    obtain rfl := DisjointCoreBack.sameCore out p
    exact ⟨model.shape.order,model.shape.bounds,
      pinned live.graph model.cert model.pad model.shape frame res scope a.order,
      ownerLinks live.origin.choose_spec.1 logic model res.owners,res.assign assigned⟩
  refine ⟨_,_,j,
    (Banks.runs 8 wipe second).mono le_rfl (max_le le_rfl wipe.output_size),out,
    ⟨done_.toMask,m.shape.nonempty,m.shape.streams,done_.links,done_.ends,done_.caches,?_⟩,
    done_.header,(done_.keys.trans a.keys.symm).trans Wipe.keys,geo.and best⟩
  filter_upwards [geo,logic.cert] with σ info cert A ca
  obtain rfl := Axis.same_input_before ca.bare cert
  exact ⟨_,info⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
