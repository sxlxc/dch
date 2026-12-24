module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.OwnerBoth
import Mathlib.Tactic

/-! A single site repairs every owner incident to either equality and preserves all earlier repairs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
open Cross Axis Overlay Historical Seeding DisjointCoreFront
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Touch
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {z : SiteData} {o : OwnerRec} {p q : List SiteData} {high : Bool}
  {dst left right : Option ℕ} {s : Mem}

def advance : Micro := .seq (visitBoth true) (.seq (visitBoth false) (.read 1 8 1))

theorem advance_runs (live : ViewGraph x r base g tab) (logic : BareLogical x I G u)
    (m : Model τ A I x c) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (links : SitesLinked x h)
    (seq : spine x = p ++ z::q) (cur : s.reg 1 = .ptr z.addr)
    (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0) :
    ∃ t k, (advance.toRoutine 8).Runs s t 64 s.size ∧ Split t.heap k f ∧
      Final x g h k ∧ SitesLinked x k ∧
      t.reg 1 = ptr q ∧ t.reg 2 = .nil ∧ t.reg 3 = .scalar 0 ∧ t.reg 0 = s.reg 0 ∧
      ∀ o ∈ owners x, ((∀ b, Cross.target tab b z ≠ some o.addr) → fixed x tab h o) →
        fixed x tab k o := by
  obtain ⟨y,a,eq,at_,n,w,tape⟩ := visit_exec live mask sp m links seq cur nil zero true
  obtain ⟨one,part,l,old⟩ := update_pair live logic m mask sp links seq true
  rw [←eq] at part
  obtain ⟨v,b,heap,here,u2,u3,u0⟩ := visit_exec live one.toMask part m l seq at_ n w false
  obtain ⟨two,last,new,now⟩ := update_pair live logic m one.toMask part l seq false
  rw [←heap] at last
  obtain ⟨_,rd,_,nxt⟩ := new _ _ _ seq
  let t := v.put 1 (ptr q)
  have ev : advance.exec s = some t := by
    rw [advance,Step.exec,a,Option.bind_some,Step.exec,b,Option.bind_some]
    simp [Step.exec,t,here,last.read rd,nxt,ptr,front]
  refine ⟨_,_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,last,
    ⟨two.toMask,fun i no => (two.off i no).trans (one.off i no)⟩,new,
    rfl,u2,u3,u0.trans tape,?_⟩
  intro o mo stay
  apply now _ mo
  by_cases eq : Cross.target tab false z = some o.addr
  · exact .inl eq
  right
  apply old _ mo
  by_cases hit : Cross.target tab true z = some o.addr
  · exact .inl hit
  exact .inr (stay (by intro b;cases b;exact eq;exact hit))


end Touch
end DCH.Unified.Merger.SpineBack
