module

public import DCH.Merger.Machine.OldPartners
import Mathlib.Tactic

/-! Describe the public state by coordinate queries on its two actual
source threads. The ordered ghost table can always be recovered from
these data. No reconstruction runs in the maintained pointer program. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment
open scoped Classical

def occurrences (A B : List Cell) (p : Point) : Owners := ⟨Partners.partner p A,Partners.partner p B⟩

theorem partner_eq {xs : List Cell} (ord : Increasing xs) {q : Cell} (hq : q∈xs) :
    Partners.partner q.point xs=some q := by
  induction xs with
  | nil => simp at hq
  | cons v vs ih =>
    rcases List.mem_cons.mp hq with rfl|mem
    · simp [Partners.partner,List.find?]
    · have ne : v.point≠q.point := fun same => ((List.pairwise_cons.mp ord).1 q mem).ne (congrArg Prod.fst same)
      simpa [Partners.partner,List.find?,ne] using ih (List.pairwise_cons.mp ord).2 mem

theorem occurrence_side (A B : List Cell) (p : Point) (d : Bool) :
    (occurrences A B p).atSide d=Partners.partner p (cells d A B) := by cases d <;> rfl

theorem owned_group {es : List Item} {A B : List Cell} (d : Bool) {e : Item} (he : e∈es)
    (agree : ∀ t∈es, ∀ b v, t.group.owners.atSide b=some v → v.point=t.group.primary.point)
    (left : ∀ b, es.filterMap (fun t => t.group.owners.atSide b)=cells b A B)
    (uniq : (es.map (fun t => t.group.primary.point)).Nodup) (order : ∀ b, Increasing (cells b A B)) :
    e.group.owners.atSide d=(occurrences A B e.group.primary.point).atSide d := by
  rw [occurrence_side]
  cases cur : e.group.owners.atSide d with
  | some v =>
    have mem : v∈cells d A B := (left d) ▸ List.mem_filterMap.mpr ⟨e,he,cur⟩
    simpa only [←agree e he d v cur] using (partner_eq (order d) mem).symm
  | none =>
    cases found : Partners.partner e.group.primary.point (cells d A B) with
    | none => rfl
    | some v =>
      have point : v.point=e.group.primary.point := of_decide_eq_true (List.find?_some (p:=fun q : Cell => decide (q.point=e.group.primary.point)) found)
      have mem := List.mem_of_find?_eq_some found
      rw [←left d] at mem
      obtain ⟨t,ht,val⟩ := List.mem_filterMap.mp mem
      have same : t=e := List.inj_on_of_nodup_map uniq ht he ((agree t ht d v val).symm.trans point)
      exact False.elim (by rw [same,cur] at val; contradiction)

structure Indexed (m : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (loc : Point → ℕ) : Prop where
  legal : I.Legal
  roots : HullRefresh.Roots m dir l r A B
  directory : Directory m.heap dir (headers l r)
  left : A.map Cell.point=I.left
  right : B.map Cell.point=I.right
  unique : (addresses A B).Nodup
  reserved : Reserved dir l r A B
  uniqueHandle : ∀ p∈(A++B).map Cell.point, ∀ q∈(A++B).map Cell.point, loc p=loc q → p=q
  separate : ∀ p∈(A++B).map Cell.point, loc p∉addresses A B
  privateHeaders : ∀ p∈(A++B).map Cell.point, loc p≠l ∧ loc p≠r ∧ loc p≠dir
  refs : ∀ p∈(A++B).map Cell.point, (∃ base, Valid m.heap (loc p) p base (occurrences A B p)) ∧
    Backlinks m.heap (loc p) (occurrences A B p) ∧ FingerTree.Code.read m.heap (loc p) 8=some (.ptr dir) ∧
    FingerTree.Code.read m.heap (loc p) 2=some (if p∈I.visible then Word.ptr (loc p) else .nil)

theorem Ready.order {m I dir l r A B es} (s : Ready m I dir l r A B es) (d : Bool) : Increasing (cells d A B) := by
  have h := (BaseChain.of_canonical (s.legal.side_canonical d)).increasing
  rw [←s.side_points d] at h
  exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp h

theorem Ready.item {m I dir l r A B es} (s : Ready m I dir l r A B es) {p : Point} (h : p∈(A++B).map Cell.point) :
    ∃ e∈es, e.group.primary.point=p ∧ e.addr=locate es p := by
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp mem with ha|hb
  · obtain ⟨e,he,_,pt,id⟩ := s.members (d:=false) ha
    exact ⟨e,he,pt.symm,id.symm⟩
  · obtain ⟨e,he,_,pt,id⟩ := s.members (d:=true) hb
    exact ⟨e,he,pt.symm,id.symm⟩

theorem Ready.indexed {m I dir l r A B es} (s : Ready m I dir l r A B es) : Indexed m I dir l r A B (locate es) := by
  have owners_ {e : Item} (he : e∈es) : e.group.owners=occurrences A B e.group.primary.point := by
    have side_ (d : Bool) := owned_group d he (fun t ht b v occ => by
      obtain ⟨_,va⟩ := (s.refs t ht).1;exact (va.rows b v occ).1) s.side s.points s.order
    -- Both option-valued projections identify the record.
    exact congrArg₂ Owners.mk (side_ false) (side_ true)
  refine ⟨s.legal,s.roots,s.directory,s.left,s.right,s.shells,s.reserved,?_,?_,?_,?_⟩
  · intro p hp q hq id
    obtain ⟨e,he,ep,ea⟩ := s.item hp
    obtain ⟨f,hf,fp,fa⟩ := s.item hq
    have same := List.inj_on_of_nodup_map s.handles he hf (ea.trans (id.trans fa.symm))
    exact ep.symm.trans (same ▸ fp)
  · intro p hp
    obtain ⟨e,he,_,ha⟩ := s.item hp
    exact ha ▸ s.separate (List.mem_map_of_mem (f:=Item.addr) he)
  · intro p hp
    obtain ⟨e,he,_,ha⟩ := s.item hp
    exact ha ▸ s.privateHeaders e he
  · intro p hp
    obtain ⟨e,he,ep,id⟩ := s.item hp
    obtain ⟨va,back,par,flag⟩ := s.refs e he
    rw [owners_ he,ep,id] at va back
    exact ⟨va,back,id ▸ par,by simpa [ep,id,markWord] using flag⟩

end DCH.Merger.Physical.SharedHandle.Creation
