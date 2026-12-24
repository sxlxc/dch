module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.MatchCuts
import Mathlib.Tactic

/-! The actual exit indices define a valid facing search plan on the two restricted chains. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical.BridgeCode
open DisjointCore DisjointCoreFront PerturbCmp Filter
open BypassTable Overlay Set
open TieBookWrapper (Heap Row)
open GuardWindowBridge Schedule
open Start.Bridge (ask align vals piece)
open PointerBridgeSearch (Links)
open SymbolicBridgeSearch (symBridgeLoop symBridgeLoop_agrees)
open MergerReplace.Search (model)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {τ : Params} {bank bank' : List Saved} {vs ws L R : List Loc} {a c : Links}
  {S T : Finset Point} {A : Inputs} {base : Heap} {pool : Finset Point} {d : Bool}
  {item : Event} {answer : SearchResult} {p q u v : Loc}

open SymbolicBridgeSearch (directionSym_chain_agrees symBridgeTarget_of_eval symBridgeLoop_final_valid)
open DisjointCoreBack

structure Coherent (item : Event) (answer : SearchResult) (τ : Params) : Prop where
  solved : Start.Ticket.Solved item answer τ
  exact_ : ∀ {S T : Finset Point} (X : SearchChain S) (Y : SearchChain T),
    item.query.A.MatchesAt τ X → item.query.B.MatchesAt τ Y →
    (∀ x ∈ S, x.1 < item.query.z.evalX τ) → (∀ x ∈ T, item.query.z.evalX τ < x.1) →
    ∀ (_plan : Plan X Y (item.query.z.evalX τ)), item.query.start = facing X.length Y.length →
      bridgeLoop X Y (item.query.z.evalX τ) item.query.jump
        (item.query.start.size+1) item.query.start = some answer

theorem coherent (valid : Schedule.Valid base pool [] item)
    (hit : symBridgeLoop item.query.A item.query.B item.query.z item.query.jump
      (item.query.start.size+1) item.query.start = some answer) :
    ∀ᶠ τ in levels, Coherent item answer τ := by
  obtain ⟨_,ok⟩ := valid.search
  obtain ⟨_,r,_,_,record⟩ := PhysMergerImpl.Phase.hit_runs ok
  obtain rfl := Option.some.inj (hit.symm.trans record.loop)
  filter_upwards [ok.valid,directionSym_chain_agrees pool _ _ _ ok.ap ok.bp ok.zp,
    record.geometry,symBridgeLoop_agrees pool _ _ _ ok.ap ok.bp ok.zp] with t witness dir geom run
  obtain ⟨_,_,a,d,ha,hd,lo,hi,den,i,j,_,goal,st⟩ := witness
  have target := symBridgeTarget_of_eval ha hd lo hi (st.2.1.2.trans_le st.2.2.1)
    (st.2.2.2.2.1.2.trans_le st.2.2.2.2.2) goal (dir a d ha hd lo hi den)
  have last := symBridgeLoop_final_valid target st hit
  refine ⟨⟨?_,last.1.2.trans_le last.2.2.1,last.2.2.2.1.2.trans_le last.2.2.2.2.2,den,geom⟩,?_⟩
  · rw [DisjointCoreBack.contacts,hit];rfl
  intro U V X Y AX BY left right plan start
  have good : item.query.start.Valid item.query.A.length item.query.B.length plan.gi plan.gj := by
    rw [start,←AX.length_eq,←BY.length_eq]
    exact plan.valid
  exact (run X Y AX BY left right den _ plan.goal _ _ good).symm.trans hit

theorem planned {X : SearchChain S} {Y : SearchChain T}
    (sol : Start.Ticket.Solved item answer τ) (l : Projects τ L X) (r : Projects τ R Y)
    (eq : item.query = ask L R a c item.query.z item.query.sep)
    (lo : ∀ x ∈ S, x.1 < item.query.z.evalX τ) (hi : ∀ x ∈ T, item.query.z.evalX τ < x.1) :
    ∃ w : Plan X Y (item.query.z.evalX τ), w.gi = answer.final.left.atIndex ∧
      w.gj = answer.final.right.atIndex := by
  have AX : item.query.A.MatchesAt τ X := by rw [eq];exact l.matchesAt
  have BY : item.query.B.MatchesAt τ Y := by rw [eq];exact r.matchesAt
  have left := sol.left
  have right := sol.right
  rw [←AX.length_eq] at left
  rw [←BY.length_eq] at right
  have start : item.query.start = facing X.length Y.length := by rw [eq,l.length,r.length];rfl
  have u : S.Nonempty := ⟨_,upperVertices_subset _ (X.valid _ left).vertex⟩
  have v : T.Nonempty := ⟨_,upperVertices_subset _ (Y.valid _ right).vertex⟩
  obtain ⟨x,y,t,hit⟩ := exists_separated_bridge u v (fun x m y n => (lo _ m).trans (hi _ n))
  obtain ⟨j,hj,ej⟩ := X.all x (l.contains _ hit.mem_left)
  obtain ⟨k,hk,ek⟩ := Y.all y (r.contains _ hit.mem_right)
  have exact_ : BridgeContacts S T (X.node j).point (Y.node k).point t := by rwa [ej,ek]
  have st : item.query.start.Valid item.query.A.length item.query.B.length j k := by
    rw [start,←AX.length_eq,←BY.length_eq]
    simp [facing,SearchPosition.Valid,Window.Inside]
    omega
  have exit := (sol.geometry X Y AX BY lo hi sol.den exact_ st).2
  let a := answer.final.left.atIndex
  let b := answer.final.right.atIndex
  have goal : BridgeContacts S T (X.node a).point (Y.node b).point
      (edgeSlope (X.node a).point (Y.node b).point) := by
    rw [AX.node_eq _ sol.left,BY.node_eq _ sol.right]
    exact exit
  refine ⟨⟨lo,hi,a,b,_,goal,?_,?_⟩,rfl,rfl⟩
  · simp [facing,SearchPosition.Valid,Window.Inside,a,b,left,right]
    omega
  change a ≤ X.length-1 ∧ 0 ≤ b
  unfold a b
  omega

end DCH.Unified.Merger.PhysMergerFinal.Cost
