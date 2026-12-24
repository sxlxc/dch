module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRows
import Mathlib.Tactic

/-! Characterization of deep positions and the moving boundary of a packing
or unpacking pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

def before (pre : List Loc) := optPtr (pre.getLast?.bind Loc.shortcut)
def after (tail : List Loc) := optPtr (tail.head?.bind Loc.shortcut)

theorem opt_nil {q : Option ℕ} : optPtr q = .nil ↔ q = none := by
  cases q <;> simp [optPtr]

theorem opt_one {q : Option ℕ} : optPtr q ≠ .scalar 1 := by
  cases q <;> simp [optPtr]

theorem Rows.lane (a : Rows x root h) (d : Bool) : ((x.lane d).map Loc.addr).Nodup := by
  have nd := a.unique
  rw [Data.all,List.map_append,List.nodup_append] at nd
  cases d
  · exact nd.1
  exact nd.2.1

theorem Rows.triple (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (hit : Deep x v.addr) :
    ∃ xs l r ys, pre = xs ++ [l] ∧ tail = r::ys ∧
      l.shortcut ≠ none ∧ v.shortcut ≠ none ∧ r.shortcut ≠ none ∧
      l.shortcut = v.shortcut ∧ r.shortcut = v.shortcut := by
  obtain ⟨b,xs,l,w,r,ys,eq,key,marks⟩ := hit
  have mw : w ∈ x.lane b := by simp [eq]
  have mv : v ∈ x.lane d := by simp [lane]
  obtain rfl := List.inj_on_of_nodup_map a.unique (inAll mw) (inAll mv) key
  have same := (a.side _ _ mw).symm.trans (a.side _ _ mv)
  subst b
  have nd := (a.lane d).of_map
  have slot := FingerTree24Mut.nodup_append_mid_inj
    (pre1:=pre) (suf1:=tail) (pre2:=xs++[l]) (suf2:=r::ys) (x:=w)
    (by simpa [lane] using nd) (by simpa using lane.symm.trans eq)
  exact ⟨_,_,_,_,slot.1,slot.2,marks⟩

theorem opt_eq {p q : Option ℕ} : optPtr p = optPtr q ↔ p = q := by
  cases p <;> cases q <;> simp [optPtr]

theorem Rows.deep_iff (a : Rows x root h) (lane : x.lane d = pre ++ v::tail) :
    Deep x v.addr ↔ optPtr v.shortcut ≠ .nil ∧ before pre = optPtr v.shortcut ∧
      after tail = optPtr v.shortcut := by
  constructor
  · intro hit
    obtain ⟨_,_,_,_,rfl,rfl,marks⟩ := a.triple lane hit
    simpa [before,after,opt_nil,opt_eq] using
      And.intro marks.2.1 marks.2.2.2
  intro hit
  cases pre using List.reverseRecOn with
  | nil => exact (hit.1 hit.2.1.symm).elim
  | append_singleton xs l =>
    cases tail with
    | nil => exact (hit.1 hit.2.2.symm).elim
    | cons r ys =>
      obtain ⟨m,e,f⟩ : v.shortcut ≠ none ∧ l.shortcut = v.shortcut ∧ r.shortcut = v.shortcut := by
        simpa [before,after,opt_nil,opt_eq] using hit
      exact ⟨d,xs,l,v,r,ys,by simpa using lane,rfl,e.symm ▸ m,m,f.symm ▸ m,e,f⟩

theorem Rows.previous (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (hit : Deep x v.addr) : before pre = optPtr v.shortcut := by
  exact ((a.deep_iff lane).mp hit).2.1

def Masked (x : Data) (enc : Bool) (vs : List Loc) (i : ℕ) : Prop :=
  Deep x i ∧ if enc then i ∉ vs.map Loc.addr else i ∈ vs.map Loc.addr

abbrev Progress (x : Data) (enc : Bool) (vs : List Loc) (h g : Heap) := Packed (Masked x enc vs) h g

theorem advance {k : Heap} (a : Progress x enc (v::vs) h g)
    (unchanged : ∀ i, i ≠ v.addr → k.lookup i = g.lookup i)
    (rd : h.lookup v.addr = some row)
    (here : k.lookup v.addr = some (compress (Masked x enc vs) v.addr row)) :
    Progress x enc vs h k := by
  refine ⟨fun i => ?_⟩
  by_cases eq : i = v.addr
  · subst i;rw [here,rd];rfl
  rw [unchanged i eq,a.lookup]
  cases h.lookup i <;> simp [compress,Masked,eq]

theorem at_cursor (a : Progress x true (v::vs) h g)
    (rd : h.lookup v.addr = some row) : g.lookup v.addr = some row :=
  (a.keep (by simp [Masked])).trans rd

theorem next_tag (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Progress x true (v::(tail++ys)) h g) :
    front (tail.map Loc.addr) = .nil ∧ after tail = .nil ∨
      ∃ i row, front (tail.map Loc.addr) = .ptr i ∧ g.lookup i = some row ∧ row 7 = after tail := by
  cases tail with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons w ws =>
    obtain ⟨_,rd,_,mark⟩ := a.cell d (pre++[v]) w ws (by simp [lane])
    exact .inr ⟨_,_,rfl,(mask.keep (by simp [Masked])).trans rd,mark⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
