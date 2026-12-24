module

public import DCH.Parametric.DynamicKeys

/-! Worst-case arbitrary-time queries after any public insert/delete
sequence in a fixed epoch. Both endpoint and occupied-block capacities
are derived from the actual issued chunks and live rank slots. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

inductive Reach : Dynamic hs A hp point tag j → ℕ → ℕ → ℕ → Prop
  | start (base : ℕ) : Reach (empty hs A hp point tag j base) 0 0 0
  | add {s : Dynamic hs A hp point tag j} {n d k} (prior : Reach s n d k) (p : Point)
      (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.outer.epoch.lines) (ticket : point (tag p)=p) :
      Reach (s.insert p big room fresh ticket).ret (n+1) d (k+(s.outer.add p big room fresh).data.issues)
  | erase {s : Dynamic hs A hp point tag j} {n d k} (prior : Reach s n d k) (i : Address) (c : Cell (epochHeight j))
      (lookup : s.outer.epoch.head.directory.cells i=some c) (live : c.live=true) (big : 256≤j) (mon : Monotone D) :
      Reach (s.erase i c lookup live big mon).ret n (d+1) (k+(s.outer.erase i c lookup live big mon).data.issues)

theorem ready (s : Dynamic hs A hp point tag j) : TreeReady (degree j) s.index := by
  obtain ⟨_,ok,_⟩ := s.staged.valid
  exact ⟨ok.tree,ok.fields⟩

theorem Reach.counts {s : Dynamic hs A hp point tag j} {n d k} (reach : Reach s n d k) :
    s.outer.epoch.count=n ∧ s.outer.epoch.lines.card+d=n ∧ keySize s.index≤2*k ∧
      k*rankBudget j+s.outer.chunkBank ≤ (n+d)*(7*rankBudget j) := by
  induction reach with
  | start base =>
    have bank := (Frame.empty_banks hs A j base).2
    exact ⟨rfl,rfl,le_rfl,by change 0*rankBudget j+(Frame.empty hs A j base).chunkBank ≤ (0+0)*(7*rankBudget j); simp [bank]⟩
  | @add s n d k prior p big room fresh ticket ih =>
    let z := s.outer.add p big room fresh
    obtain ⟨count,size,key,issued⟩ := ih
    have afterCard := Finset.card_insert_of_notMem fresh
    have bound := add_keys (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) hp point tag s.index s.ready z.data
    have pay := z.issued
    refine ⟨z.count.trans (congrArg (·+1) count),?_,?_,?_⟩
    · change z.after.epoch.lines.card+d=n+1; rw [z.geometry,afterCard]; omega
    · change keySize (applyAdded hp point tag (degree j) s.index z.data).ret ≤ 2*(k+z.data.issues)
      change keySize (applyAdded hp point tag (degree j) s.index z.data).ret ≤ keySize s.index+2*z.data.issues at bound
      omega
    · change (k+z.data.issues)*rankBudget j+z.after.chunkBank ≤ (n+1+d)*(7*rankBudget j)
      have eq : n+1+d=n+d+1 := by omega
      rw [eq,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  | @erase s n d k prior i c lookup alive big mon ih =>
    let z := s.outer.erase i c lookup alive big mon
    obtain ⟨count,size,key,issued⟩ := ih
    have afterCard := Finset.card_erase_add_one (deleted_live s.outer.epoch c i lookup alive)
    have bound := erase_keys (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) hp point tag s.index s.ready z.data
    have pay := z.issued
    refine ⟨z.count.trans count,?_,?_,?_⟩
    · change z.after.epoch.lines.card+(d+1)=n; rw [z.geometry]; omega
    · change keySize (applyRemoved hp point tag (degree j) s.index z.data).ret ≤ 2*(k+z.data.issues)
      change keySize (applyRemoved hp point tag (degree j) s.index z.data).ret ≤ keySize s.index+2*z.data.issues at bound
      omega
    · change (k+z.data.issues)*rankBudget j+z.after.chunkBank ≤ (n+(d+1))*(7*rankBudget j)
      rw [←Nat.add_assoc,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

theorem Reach.capacity {s : Dynamic hs A hp point tag j} {n d k} (reach : Reach s n d k) (big : 256≤j) :
    (family (s.outer.store.views s.outer.valid)).card ≤ blockCap j ∧ keySize s.index ≤ 2^(j+6) := by
  obtain ⟨count,size,key,issued⟩ := reach.counts
  have hist := s.outer.epoch.valid.2.1.1
  have slots := (epoch_blocks big s.outer.epoch.capacity).1
  rw [←hist,←List.length_flatten] at slots
  let views := s.outer.store.views s.outer.valid
  have few : (family views).card ≤ views.length := by
    unfold family
    exact (Finset.card_le_card (Finset.erase_subset ..)).trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))
  have cap : n ≤ 2^(j+1) := count ▸ s.outer.epoch.capacity
  have hpos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have times : k*rankBudget j ≤ (7*(n+d))*rankBudget j := by
    rw [Nat.mul_comm 7 _,Nat.mul_assoc]; exact (Nat.le_add_right ..).trans issued
  have chunk := Nat.le_of_mul_le_mul_right times hpos
  refine ⟨few.trans ?_,?_⟩
  · change (s.outer.epoch.head.ranks.flatten.map _).length ≤ _; rw [List.length_map]; exact slots
  · rw [pow_succ] at cap
    rw [pow_add,show (2:ℕ)^6=64 by decide]; omega

theorem Reach.vertical {s : Dynamic hs A hp point tag j} {n d k} (reach : Reach s n d k) (big : 256≤j) (x : ℝ) :
    let out := s.index.endpoints.root.descend (fun u => hp.vertical (s.index.db.heaps u).heap x) (lower x) x
    VerticalAnswer s.outer.epoch.lines x out.ret ∧ out.time ≤ (36*hp.factor+13)*j := by
  obtain ⟨activity,rep⟩ := s.represented
  obtain ⟨blocks,keys⟩ := reach.capacity big
  have answer := Maintenance.vertical big rep blocks keys x
  rw [family_cover,frame_covered s.outer] at answer
  exact answer

theorem Reach.directional {s : Dynamic hs A hp point tag j} {n d k} (reach : Reach s n d k) (big : 256≤j)
    (f : V → ℝ → TimeM ℕ (Option Point)) (x : ℝ)
    (call : ∀ {v S n}, hp.rep v S n → n≤j^4 → DirectionalAnswer S x (f v x).ret ∧ (f v x).time≤hp.factor*logBudget (j^4)) :
    let out := s.index.endpoints.root.descend (fun u => f (s.index.db.heaps u).heap x) (directedLower x) x
    DirectionalAnswer s.outer.epoch.lines x out.ret ∧ out.time ≤ (36*hp.factor+13)*j := by
  obtain ⟨_,rep⟩ := s.represented
  obtain ⟨blocks,keys⟩ := reach.capacity big
  have ans := Maintenance.directional big rep blocks keys f x call
  rw [family_cover,frame_covered s.outer] at ans
  exact ans

theorem Reach.contact (hp : Heap V E) {s : Dynamic hs A hp.toVerticalHeap point tag j} {n d k} (reach : Reach s n d k)
    (big : 256≤j) (q : Point) :
    let out := s.index.endpoints.root.contact (fun u => hp.contact (s.index.db.heaps u).heap q) q none
    ((Envelope.activity s.outer.epoch.lines q).Nonempty → BoundAnswer s.outer.epoch.lines q out.ret) ∧ out.time ≤ (36*hp.factor+13)*j := by
  obtain ⟨_,rep⟩ := s.represented
  obtain ⟨blocks,keys⟩ := reach.capacity big
  have ans := Maintenance.contact hp big rep blocks keys q
  rw [family_cover,frame_covered s.outer] at ans
  exact ans

end DCH.Parametric.Outer.Catalog.Dynamic
