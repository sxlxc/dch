module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Upper
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewJump
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Jump
import DCH.Unified.Merger.SpineBack.PinRegisters
import Mathlib.Tactic

/-! One upper-lane instruction block either advances to the next site or writes a pin and follows a shortcut. -/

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

def StepAt (x : Data) (τ : Params) (c : Columns) (d : Bool) (s : Machine)
    (v : Loc) (vs : List Loc) (z : SiteData) (zs post : List SiteData) (g h f : Heap) :=
  if c.hi z ≤ (v.eval τ).1 then
    ∃ y, Part d s y 1 ∧ y.heap = s.heap ∧ Port y (.ptr v.addr) zs post
  else
    ∃ y tail, Part d s y 1 ∧ Port y (Ends.first tail) (z::zs) post ∧ Skips x vs tail ∧
      Split y.heap (mark x τ c h v z) f ∧ Pin.State x g (mark x τ c h v z) ∧
      CutEndpoints x (mark x τ c h v z) ∧
      (Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 →
        Extract.Pin (mark x τ c h v z) v (.ptr z.addr)) ∧
      (∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i)

theorem upper_turn (live : ViewGraph x r base g tab) (sv : Survey x r g τ c)
    (st : Pin.State x g h) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    (a : Port s (.ptr v.addr) (z::zs) post) (chain : spine x = l ++ (z::zs ++ post))
    (diff : d ≠ z.polarity) (plain : ¬scalarTag g v.addr) {pre : List Loc} (cut : x.lane d = pre ++ v::vs) :
    StepAt x τ c d s v vs z zs post g h f := by
  have mz : z ∈ spine x := by simp [chain]
  obtain ⟨u,load,hp,b,eq⟩ := load_side live sv st sp mz a d
  have part : Split u.heap h f := hp.symm ▸ sp
  have cur : Cursor u .nil .nil (ptr post) (v::vs) (z::(zs++post)) :=
    ⟨b.zero,b.root,b.lane,b.cell,b.nil,b.stop⟩
  obtain ⟨j,save,heap,ready,tag,saved⟩ := saveViewRuns live st.toMask part cut plain cur
  obtain ⟨y,go,out⟩ := tickMasked_runs live sv st (heap.symm ▸ part) plain cut (l:=l) (zs:=zs++post) chain ready
  obtain ⟨tag',saved'⟩ := tickMaskedSaved go
  have tag := tag'.trans tag
  have saved := saved'.trans saved
  have finish {t} (jump_ : (jump.toRoutine 20).Runs y t 5 y.size) : Part d s t 1 := by
    have ne : u.reg 18 ≠ u.reg 20 := by simp [b.lane,b.nil]
    have p : upper.Runs u t (3+1+(Pin.rate+1+5)+1) u.size :=
      (ifEq_false ne (Routine.seq_runs 20 save (Routine.seq_runs 20 go jump_))).mono le_rfl
        (max_le le_rfl (max_le le_rfl (max_le save.output_size (go.output_size.trans save.output_size))))
    have step : (ifEq 22 23 (reset.toRoutine 20) upper).Runs u t (3+1+(Pin.rate+1+5)+1+1) u.size :=
      (ifEq_false (mt eq.mp diff) p).mono le_rfl (max_le le_rfl le_rfl)
    intro _ _ tail
    exact Part.one (a.ne live chain)
      ((Routine.seq_runs 20 load step).mono (by omega) (max_le le_rfl load.output_size)) tail
  unfold Outcome at out
  unfold StepAt
  split at out
  · rename_i past
    rw [ite_eq_left past]
    have ptr : y.reg 18 = .ptr v.addr := out.1.lane
    exact ⟨y,finish (jumpPast (ptr.trans saved.symm)),out.2.trans (heap.trans hp),
      out.1.tape,out.1.root,ptr,out.1.site,out.1.nil,out.1.head⟩
  rename_i low
  rw [ite_eq_right low]
  have mv : v ∈ x.lane d := by simp [cut]
  obtain ⟨st',p,pin,off⟩ := markView live st sp mv mz τ c
  have p : Split y.heap (mark x τ c h v z) f := by rw [out.2,heap,hp]; exact p
  have ep := markEnds live.origin.choose_spec.1 ends (inAll mv) off
  obtain ⟨t,tail,step,hp,now,skip⟩ := jump_raw live st'.toMask ep p cut out.1 saved tag
  exact ⟨t,tail,finish step,now,skip,hp.symm ▸ p,st',ep,pin,off⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
