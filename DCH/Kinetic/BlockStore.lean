module

public import DCH.Kinetic.BlockCalls

/-! Total primary operations. A vacant block may carry positive historical
weight after an out-of-domain call. A legal join or deletion selects a
completed checked merger run, whose public time is its certified work. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.BlockState

open JoinDelete Merger CleanBlock ChainTree Finset Cslib.Algorithms.Lean

structure Store {σ} (rep : σ → Inputs → LocatorTable → Prop) where
  weight : ℕ
  block : Option (Core rep)
  cap : ∀ b ∈ block, b.count ≤ weight

def Store.lines {σ rep} (s : Store (σ := σ) rep) := s.block.elim ∅ Core.lines

def Store.bank {σ rep} (φ : σ → ℕ) (C : ℕ) (s : Store (σ := σ) rep) :=
  s.block.elim 0 (fun b => (b.funds φ C).toNat)

def Store.space {σ rep} (ops : Operations σ) (s : Store (σ := σ) rep) :=
  s.block.elim 0 (Core.space ops) + 1

def vacant {σ} (rep : σ → Inputs → LocatorTable → Prop) (w : ℕ) : Store rep :=
  ⟨w,none,by simp⟩

def padded {σ rep} (s : Store (σ := σ) rep) (w : ℕ) (hw : s.weight ≤ w) : Store rep :=
  ⟨w,s.block,fun b h => (s.cap b h).trans hw⟩

def leaf {σ} (rep : σ → Inputs → LocatorTable → Prop) (p : Point) : TimeM ℕ (Store rep) :=
  ⟨⟨1,some (singleton rep p),by simp [singleton]⟩,32⟩

def budget (C : ℕ) := 400*(C+1)

theorem Store.fit {σ rep} (s : Store (σ := σ) rep) : s.lines.card ≤ s.weight := by
  cases h : s.block with
  | none => simp [Store.lines,h]
  | some b => simpa [Store.lines,h] using b.fit.trans (s.cap b (by simp [h]))

theorem Store.space_ok {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (s : Store rep) :
    s.space ops ≤ budget C*(s.weight+1) := by
  cases h : s.block with
  | none => change s.block.elim 0 _ + 1 ≤ _; rw [h]; change 0 < 400*(C+1)*(s.weight+1); positivity
  | some b =>
    have bound := b.space_bound hs
    have cap := s.cap b (by simp [h])
    simp only [Store.space,h,Option.elim_some,budget]
    nlinarith [Nat.mul_le_mul_left (22*(C+1)) cap]

structure JoinOK {σ ops rep φ C} (a b : Store (σ := σ) rep) (z : TimeM ℕ (Store rep)) : Prop where
  set_eq : Disjoint a.lines b.lines → z.ret.lines = a.lines ∪ b.lines
  weight : z.ret.weight = a.weight + b.weight
  work : z.time+z.ret.bank φ C ≤ a.bank φ C+b.bank φ C+budget C*(a.weight+b.weight)
  evaluated : ∀ c ∈ a.block, ∀ d ∈ b.block, Disjoint c.lines d.lines →
    ∃ f ∈ z.ret.block, Joined (ops := ops) c d f z.time

def joinCall {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (a b : Store rep) :
    {z : TimeM ℕ (Store rep) // JoinOK (ops := ops) (φ := φ) (C := C) a b z} := by
  classical
  let w := a.weight+b.weight
  cases ha : a.block with
  | none =>
    refine ⟨⟨padded b w (by dsimp [w]; omega),0⟩,⟨?_,rfl,?_,?_⟩⟩
    · simp [Store.lines,padded,ha]
    · simp [Store.bank,padded,ha]
    · simp [ha]
  | some c =>
    cases hb : b.block with
    | none =>
      refine ⟨⟨padded a w (by dsimp [w]; omega),0⟩,⟨?_,rfl,?_,?_⟩⟩
      · simp [Store.lines,padded,hb]
      · simp [Store.bank,padded,hb]
      · simp [hb]
    | some d =>
      by_cases dis : Disjoint c.lines d.lines
      · let ex := join_exists hs c d dis
        let f := ex.choose
        let work := ex.choose_spec.choose
        obtain ⟨ran,data,count,cost⟩ := ex.choose_spec.choose_spec
        have ca := a.cap c (by simp [ha])
        have cb := b.cap d (by simp [hb])
        let out : Store rep := ⟨w,some f,by simpa [w] using (by omega : c.count+d.count ≤ a.weight+b.weight) |> (count ▸ ·)⟩
        refine ⟨⟨out,work⟩,⟨?_,rfl,?_,?_⟩⟩
        · simpa [Store.lines,out,ha,hb] using fun _ => data
        · change work+_ ≤ _
          simp only [Store.bank,out,ha,hb,Option.elim_some]
          have c₁ := c.nonnegative φ C
          have c₂ := d.nonnegative φ C
          have c₃ := f.nonnegative φ C
          apply Int.ofNat_le.mp
          push_cast
          rw [Int.toNat_of_nonneg c₁,Int.toNat_of_nonneg c₂,Int.toNat_of_nonneg c₃]
          change (work:ℤ) + f.funds φ C ≤ _ at cost
          have gain := Nat.mul_le_mul_left (budget C) (Nat.add_le_add ca cb)
          unfold budget at *
          push_cast
          exact cost.trans (by exact_mod_cast add_le_add_right (Int.ofNat_le.mpr gain) _)
        · rintro x hx y hy _
          obtain rfl : c = x := by simpa [ha] using hx
          obtain rfl : d = y := by simpa [hb] using hy
          exact ⟨f,rfl,ran⟩
      · refine ⟨⟨vacant rep w,0⟩,⟨?_,rfl,?_,?_⟩⟩
        · simp [Store.lines,ha,hb,dis]
        · simp [Store.bank,vacant]
        · simp [ha,hb,dis]

structure EraseOK {σ ops rep φ C} (s : Store (σ := σ) rep) (p : Point) (z : TimeM ℕ (Store rep)) : Prop where
  set_eq : p ∈ s.lines → z.ret.lines = s.lines.erase p
  weight : z.ret.weight = s.weight
  work : p ∈ s.lines → z.time+z.ret.bank φ C ≤ s.bank φ C+budget C*logBudget s.weight
  evaluated : ∀ c ∈ s.block, p ∈ c.lines → ∃ f ∈ z.ret.block, Erased (ops := ops) c p f z.time

def eraseCall {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (s : Store rep) (p : Point) :
    {z : TimeM ℕ (Store rep) // EraseOK (ops := ops) (φ := φ) (C := C) s p z} := by
  classical
  cases h : s.block with
  | none => exact ⟨⟨s,0⟩,⟨by simp [Store.lines,h],rfl,by simp [Store.lines,h],by simp [h]⟩⟩
  | some c =>
    by_cases member : p ∈ c.lines
    · let ex := erase_exists hs c p member
      let f := ex.choose
      let work := ex.choose_spec.choose
      obtain ⟨ran,data,count,cost⟩ := ex.choose_spec.choose_spec
      have cap := s.cap c (by simp [h])
      let out : Store rep := ⟨s.weight,some f,by
        intro x hx
        obtain rfl : f = x := by simpa using hx
        exact count ▸ cap⟩
      refine ⟨⟨out,work⟩,⟨?_,rfl,?_,?_⟩⟩
      · simpa [Store.lines,out,h] using fun _ => data
      · intro _
        change work+_ ≤ _
        simp only [Store.bank,out,h,Option.elim_some]
        apply Int.ofNat_le.mp
        push_cast
        rw [Int.toNat_of_nonneg (f.nonnegative φ C),Int.toNat_of_nonneg (c.nonnegative φ C)]
        have gain := Nat.mul_le_mul_left (budget C) (Rebuild.logBudget_mono cap)
        change (work:ℤ)+f.funds φ C ≤ _ at cost
        unfold budget at *
        push_cast
        exact cost.trans (by exact_mod_cast add_le_add_right (Int.ofNat_le.mpr gain) _)
      · rintro x hx _
        obtain rfl : c = x := by simpa [h] using hx
        exact ⟨f,rfl,ran⟩
    · exact ⟨⟨s,0⟩,⟨by simp [Store.lines,h,member],rfl,by simp,by simp [h,member]⟩⟩

end DCH.Kinetic.BlockState
