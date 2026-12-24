module

public import DCH.Parametric.SymbolicWriteScope

/-! Every finite expression in a report is made from its primary
window and the two adjacent input lines. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {S : Set Point}

def inside (S : Set Point) (o : Option Point) := ∀ x∈o,x∈S

theorem some_inside {x : Point} (m : x∈S) : inside S (some x) := by
  rintro _ h;obtain rfl := Option.some.inj h;exact m

theorem or_inside {a b : Option Point} (l : inside S a) (r : inside S b) : inside S (a.or b) := by
  cases a with | none => exact r | some x => exact l

theorem head_inside (xs : List Point) (sub : all (·∈S) xs) : inside S xs.head? := by
  cases xs with | nil => intro _ m;contradiction | cons x xs => exact some_inside (sub _ List.mem_cons_self)

theorem last_inside (xs : List Point) (sub : all (·∈S) xs) : inside S xs.getLast? := by
  intro x m
  exact sub x (List.mem_of_mem_getLast? m)

theorem stream_origin (l r : Option Point) (xs : List Point) (left : inside S l) (right : inside S r) (sub : all (·∈S) xs) :
    all (arc S) (arcStream l r xs).ret := by
  induction xs generalizing l with
  | nil => intro _ h;contradiction
  | cons p ps ih =>
    have pm := sub p List.mem_cons_self
    have tail : all (·∈S) ps := fun x m => sub x (List.mem_cons_of_mem _ m)
    intro a m;rcases List.mem_cons.mp m with rfl|m
    · exact ⟨pm,lower_leaf pm (or_inside (head_inside ps tail) right),upper_leaf pm left⟩
    · exact ih (some p) (some_inside pm) tail a m

theorem describe_origin (l r : Option Point) (cs : List (List Point)) (left : inside S l) (right : inside S r)
    (sub : all (·∈S) cs.flatten) : all (report S) (describe l r cs).ret := by
  induction cs generalizing l with
  | nil => intro _ h;contradiction
  | cons c cs ih =>
    have front : all (·∈S) c := fun x m => sub x (List.mem_append_left _ m)
    have tail : all (·∈S) cs.flatten := fun x m => sub x (List.mem_append_right _ m)
    cases c with
    | nil => exact ih l left tail
    | cons p ps =>
      have pm := front p List.mem_cons_self
      have tm : (p::ps).getLastD p∈S := by rw [List.getLastD_cons];exact front _ (List.getLastD_mem_cons (a:=p) (l:=ps))
      have neighbor : inside S (cs.head?.bind List.head?) := by
        cases cs with
        | nil => intro x m;contradiction
        | cons d ds => exact head_inside d (fun x m => tail x (List.mem_append_left _ m))
      intro a m;rcases List.mem_cons.mp m with rfl|m
      · exact ⟨lower_leaf tm (or_inside neighbor right),upper_leaf pm left,stream_origin _ _ _ left (or_inside neighbor right) front⟩
      · exact ih _ (some_inside tm) tail a m

theorem source_scope {T : Finset Point} {a : Call} (source : a.From T) (sub : (T : Set Point)⊆S) :
    all (report S) a.reports := by
  intro r mem
  obtain ⟨B,b,pre,post,cs,eq,_,m⟩ := source r mem
  have ok : all (·∈S) (pre++cs.flatten++post) := by
    intro x hx;rw [←eq] at hx;exact sub (b (upperVertices_subset _ (mem_upperChain.mp hx)))
  exact describe_origin _ _ _ (last_inside _ (fun x hx => ok x (List.mem_append_left _ (List.mem_append_left _ hx))))
    (head_inside _ (fun x hx => ok x (List.mem_append_right _ hx)))
    (fun x hx => ok x (List.mem_append_left _ (List.mem_append_right _ hx))) r m

def addresses (K : Set ℕ) : Call → Prop
  | .publish ids _ => all (·∈K) ids
  | .erase i => i∈K

theorem call {V E} (hp : VerticalHeap V E) {old new_ : Point→ℕ} {point next : ℕ→Point} {tag tag' : Point→ℕ}
    {K : Set ℕ} (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (names : ∀ p∈S,tag p=tag' p ∧ tag p∈K) (j : ℕ) (s : Mutable V) (v : mutable S K s) (c : Call)
    (ids : addresses K c) (rs : all (report S) c.reports) : c.exec hp point old tag j s=c.exec hp next new_ tag' j s ∧
      mutable S K (c.exec hp point old tag j s).ret.data := by
  cases c with
  | publish gone born => exact transaction hp ex dec names _ s v gone ids born rs
  | erase i => exact ⟨by simp only [Call.exec,BucketMemory.erase_congr hp s.db i (dec i ids)],v.1,v.2.1.remove hp point i ids,v.2.2⟩

theorem running {V E} (hp : VerticalHeap V E) {old new_ : Point→ℕ} {point next : ℕ→Point} {tag tag' : Point→ℕ}
    {K : Set ℕ} (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (names : ∀ p∈S,tag p=tag' p ∧ tag p∈K) (j : ℕ) (s : Mutable V) (v : mutable S K s) (cs : List Call)
    (valid : ∀ c∈cs,addresses K c ∧ all (report S) c.reports) :
    run hp point old tag j s cs=run hp next new_ tag' j s cs ∧ mutable S K (run hp point old tag j s cs).ret.data := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,v⟩
  | cons c cs ih =>
    have ⟨a,b⟩ := valid c List.mem_cons_self
    have z := call hp ex dec names j s v c a b
    have t := ih _ z.2 (fun x m => valid x (List.mem_cons_of_mem _ m))
    exact ⟨by simp only [run,←z.1,t.1],t.2⟩

end DCH.IntervalTree.Sentinels.Symbolic.Support
