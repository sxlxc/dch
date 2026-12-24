module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPacket
import Mathlib.Tactic

/-! The scalar mask changes precisely at the removed and inserted locators.
This includes deletion with no replacement vertices. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

theorem split_at (e : xs ++ ys = pre ++ v :: tail) :
    (∃ w, xs = pre ++ v::w ∧ tail = w ++ ys) ∨
      (∃ w, ys = w ++ v::tail ∧ pre = xs ++ w) := by
  rcases List.append_eq_append_iff.mp e with ⟨w,eq,more⟩|⟨w,eq,more⟩
  · exact .inr ⟨w,more,eq⟩
  cases w with
  | nil =>
    simp only [List.append_nil,List.nil_append] at eq more
    exact .inr ⟨[],more.symm,by simp [eq]⟩
  | cons a w =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj more
    exact .inl ⟨w,eq,rfl⟩

theorem left_end {z : Loc} {k : Option ℕ} (marks : ∀ v ∈ vs ++ [z], v.shortcut = k) :
    after (vs ++ z::tail) = optPtr k := by
  cases vs with
  | nil => exact congrArg optPtr (marks z (by simp))
  | cons v vs => exact congrArg optPtr (marks v (by simp))

theorem right_end {z : Loc} {k : Option ℕ} (marks : ∀ v ∈ z::vs, v.shortcut = k) :
    before ((pre++[z])++vs) = optPtr k := by
  cases vs using List.reverseRecOn with
  | nil => simp [before,marks z (by simp)]
  | append_singleton ys v =>
    rw [←List.append_assoc (pre++[z]) ys [v],before,List.getLast?_concat]
    exact congrArg optPtr (marks v (by simp))

theorem present (lane : x.lane d = pre ++ v::tail)
    (p : before pre = optPtr v.shortcut) (hit : v.shortcut ≠ none)
    (q : after tail = optPtr v.shortcut) : Deep x v.addr := by
  cases pre using List.reverseRecOn with
  | nil => exact (hit (opt_nil.mp p.symm)).elim
  | append_singleton xs a =>
    cases tail with
    | nil => exact (hit (opt_nil.mp q.symm)).elim
    | cons z ys =>
      have l : a.shortcut = v.shortcut := by simpa [before,opt_eq] using p
      have r : z.shortcut = v.shortcut := by simpa [after,opt_eq] using q
      exact ⟨d,xs,a,v,z,ys,by simpa using lane,rfl,l.symm ▸ hit,hit,r.symm ▸ hit,l,r⟩

theorem exchange (lane : x.lane b = ((pre++[lo])++xs)++hi::tail)
    (now : y.lane b = ((pre++[lo])++ys)++hi::tail)
    (other : x.lane (!b) = y.lane (!b))
    {k : Option ℕ} (marks : ∀ v ∈ lo::ys++[hi], v.shortcut = k)
    (deep : Deep x i) : Deep y i ∨ i ∈ xs.map Loc.addr := by
  obtain ⟨d,L,l,v,r,R,eq,rfl,p,m,q,lp,rq⟩ := deep
  by_cases ne : d = b
  · subst d
    have e : ((pre++[lo])++xs)++hi::tail = (L++[l])++v::r::R := by rw [←lane,eq];simp
    have left : before (L++[l]) = optPtr v.shortcut := by simp [before,lp]
    have right : after (r::R) = optPtr v.shortcut := by simp [after,rq]
    rcases split_at e with ⟨ws,seen,fringe⟩|⟨ws,seen,fringe⟩
    · rcases split_at seen with ⟨us,prefix_,suffix_⟩|⟨us,inside,_⟩
      · have ride : y.lane b = (L++[l]) ++ v::(us ++ (ys ++ hi::tail)) := by
          rw [now,prefix_];simp
        apply Or.inl
        apply present ride left m
        cases us with
        | nil =>
          have eq : lo = v := Option.some.inj (by simpa using congrArg List.getLast? prefix_)
          rw [←eq,marks lo (by simp)]
          exact left_end (vs:=ys) (z:=hi) (tail:=tail) fun v mem => marks v (by simp at mem ⊢;tauto)
        | cons a rest =>
          rw [suffix_] at fringe
          have same : r = a := (List.cons.inj fringe).1
          simp [after,←same,rq]
      exact Or.inr (List.mem_map_of_mem (by simp [inside]))
    have ride : y.lane b = (((pre++[lo])++ys)++ws) ++ v::r::R := by
      rw [now,seen];simp
    apply Or.inl
    apply present ride _ m right
    cases ws using List.reverseRecOn with
    | nil =>
      rw [List.append_nil]
      have eq : hi = v := (List.cons.inj seen).1
      rw [←eq,marks hi (by simp)]
      exact right_end (fun z n => marks z (List.mem_append_left _ n))
    | append_singleton ws a =>
      rw [←List.append_assoc ((pre++[lo])++xs) ws [a]] at fringe
      rw [←List.append_assoc ((pre++[lo])++ys) ws [a],before,List.getLast?_concat]
      have same : l = a := Option.some.inj (by
        simpa only [List.getLast?_concat] using congrArg List.getLast? fringe)
      exact congrArg optPtr (same ▸ lp : a.shortcut = v.shortcut)
  have side : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  exact Or.inl ⟨d,L,l,v,r,R,by rw [side,←other,←side,eq],rfl,p,m,q,lp,rq⟩

theorem Buried.mask (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h) (ends : TaggedCuts x)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (ok : J.Legal) :
    Deep y i ↔ (Deep x i ∧ i ≠ a.pivot.addr) ∨ i ∈ vs.map Loc.addr := by
  obtain ⟨pre,tail,prior,now⟩ := model.span
  have before_ : x.lane b = (pre++[lo])++[a.pivot]++hi::tail := by simp [prior]
  have marks (v) (m : v ∈ lo::vs++[hi]) : v.shortcut = a.pivot.shortcut := by
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · exact buried.left
      exact buried.fresh lay model ok _ m
    rw [List.mem_singleton.mp m,buried.right]
  have old (v) (m : v ∈ lo::[a.pivot]++[hi]) : v.shortcut = a.pivot.shortcut := by
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [buried.left,buried.right]
  constructor
  · intro hit
    by_cases fresh : i ∈ vs.map Loc.addr
    · exact .inr fresh
    have past := (exchange now before_ model.other old hit).resolve_right fresh
    refine .inl ⟨past,?_⟩
    intro eq
    subst i
    obtain ⟨d,xs,p,v,q,ys,live,addr,_⟩ := hit
    have mv : v ∈ y.lane d := by simp [live]
    have member : v ∈ x.all := by
      by_cases e : d = b
      · subst d
        have off : v ∉ vs := fun n => fresh (List.mem_map.mpr ⟨_,n,addr⟩)
        apply inAll (b:=b)
        simp [now,prior] at mv ⊢
        tauto
      have side : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
      rw [side,model.other] at mv;exact inAll mv
    have rows := of_layout lay ends
    have mp : a.pivot ∈ x.lane b := by simp [prior]
    have same := List.inj_on_of_nodup_map rows.unique member (inAll mp) addr
    subst v
    by_cases e : d = b
    · subst d
      have nd := (rows.lane b).of_map
      rw [prior,List.nodup_append,List.nodup_cons,List.nodup_cons] at nd
      have off : a.pivot ∉ vs := fun n => fresh (List.mem_map_of_mem n)
      simp [now,off] at mv
      rcases mv with m|eq|eq|m
      · exact nd.2.2 _ m _ (by simp) rfl
      · exact nd.2.1.1 (by simp [eq])
      · exact nd.2.1.2.1 (by simp [eq])
      exact nd.2.1.2.1 (.tail _ m)
    have side : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
    rw [side,model.other,←side] at mv
    exact e ((rows.side _ _ mv).symm.trans (rows.side _ _ mp))
  rintro (⟨hit,ne⟩|hit)
  · exact (exchange before_ now model.other.symm marks hit).resolve_right (by simp [ne])
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hit
  exact buried.deep lay model ok v m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
