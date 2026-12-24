module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Start
import Mathlib.Tactic

/-! The two physical passes charge upper vertices and a constant number of steps per cell. -/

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

theorem one_site (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (sv : Survey x r g τ c) (chain : spine x = l ++ (z::zs ++ post))
    (st : Pin.State x g h) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    {word : Word} (a : Port s word (z::zs) post)
    (start : Start x τ c d (z::zs) word) :
    ∃ t k w, Part d s t (room x τ c d z) ∧ Split t.heap k f ∧ Pin.State x g k ∧
      CutEndpoints x k ∧ Effect x τ c h k (x.lane d) [z] ∧ Port t w zs post ∧
      Start x τ c d zs w := by
  have mz : z ∈ spine x := by simp [chain]
  by_cases same : d = z.polarity
  · obtain ⟨t,go,hp,out,ma⟩ := lower_turn live sv st sp a chain same
    rw [room,ite_eq_left same]
    refine ⟨t,_,_,go,hp.symm ▸ sp,st,ends,Effect.empty ?_,out,lower_start m sv chain same ma⟩
    intro v mv _ y my _ dir
    obtain rfl := List.mem_singleton.mp my
    exact dir ((DisjointCoreFront.lane_side live.graph mv).trans same)
  obtain ⟨pre,raw,cut,rfl,left,gap⟩ := start z rfl same
  have width := sv.order.width _ mz
  obtain ⟨t,k,w,part,out,res,e,impact,b,step⟩ :=
    cell live sv chain same _ cut (fun _ n ok => (left _ n ok).trans width) st ends sp a le_rfl
  rw [room,ite_eq_right same]
  refine ⟨_,_,_,part.mono (fuel_inside width cut gap),out,res,e,
    ⟨impact.assign,impact.off,impact.carry,?_⟩,b,next_start sv chain step⟩
  intro v mv en y my pos
  obtain rfl := List.mem_singleton.mp my
  rw [cut] at mv
  exact impact.written _ ((List.mem_append.mp mv).resolve_left
    (fun n => pos.1.not_gt (left _ n en))) en _ List.mem_cons_self pos

def ticks (x : Data) (τ : Params) (c : Columns) (d : Bool) (zs : List SiteData) :=
  speed * bill x τ c d zs + 2

theorem sweep_runs (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (sv : Survey x r g τ c) (chain : spine x = l ++ (zs ++ post))
    (st : Pin.State x g h) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    {word : Word} (a : Port s word zs post)
    (start : Start x τ c d zs word) :
    ∃ t k, (sweep d).Runs s t (ticks x τ c d zs) s.size ∧ Split t.heap k f ∧
      Pin.State x g k ∧ CutEndpoints x k ∧ Effect x τ c h k (x.lane d) zs := by
  induction zs generalizing l h s word with
  | nil =>
    have done_ : s.reg 19 = s.reg 21 := a.cell.trans a.stop.symm
    exact ⟨s,h,(whileNeq_done done_).mono (by simp [ticks,bill]) le_rfl,sp,st,ends,.empty (by simp)⟩
  | cons z zs ih =>
    obtain ⟨t,k,w,go,part,st',e,res,b,next_⟩ := one_site live m sv chain st ends sp a start
    obtain ⟨y,j,run,out,b',e',res'⟩ :=
      ih (l:=l++[z]) (by simpa using chain) st' e part b next_
    have full := go run
    simp only [ticks,bill,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_assoc] at full ⊢
    exact ⟨_,_,full,out,b',e',res.append res' (fun _ n => inAll n) (by simp [chain])⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective
