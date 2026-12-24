module

public import DCH.Merger.Machine.LostEqualityCrossStep

/-! Run the crossing callbacks in order. Only the four input pointers
and the three event addresses plus the face address cross the callback
boundary. Point-indexed maps describe the order and addresses in the
proof. The evaluator does not query them. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

inductive CrossBatch (side : Bool) (cur stop : Word) :
    Mem → List Shells → Mem → List (OwnerPair × ℕ) → ℕ → Prop where
  | done (s : Mem) : CrossBatch side cur stop s [] s [] 1
  | more {s u t src rest item out a b}
      (step : CrossStep side cur stop s src u item a)
      (next : CrossBatch side cur stop u rest t out b) :
      CrossBatch side cur stop s (src::rest) t (item::out) (a+1+b)

inductive ReadBatch (side : Bool) (pick : MarkerReader) :
    Mem → List Shells → Mem → List (OwnerPair × ℕ) → ℕ → Prop where
  | done (s : Mem) : ReadBatch side pick s [] s [] 1
  | more {s u t src rest item out a b}
      (step : ReadStep side pick s src u item a)
      (next : ReadBatch side pick u rest t out b) :
      ReadBatch side pick s (src::rest) t (item::out) (a+1+b)

def batchIds (old : Point→Option OwnerPair) (items : Point→Binding) : List Point→List ℕ
  | [] => []
  | q::qs => batchIds old items qs ++ (items q).ids (old q)

def batchCost (len : ℕ) := (stepLimit+1)*len+1

structure BatchResult (side : Bool) (cur stop : Word) (s : Mem) (qs : List Point)
    (edges : Point→Proposal) (old : Point→Option OwnerPair) (t : Mem) (items : Point→Binding)
    (work : ℕ) : Prop where
  run : CrossBatch side cur stop s (qs.map fun q => shells (edges q)) t (qs.map fun q => (items q).out) work
  bill : work≤batchCost qs.length
  alloc : Allocated s.heap t.heap (batchIds old items qs)
  data : ∀q∈qs,CrossExit t.heap side q (edges q) (old q) (items q)
  replay : ∀pick,(∀q∈qs,ReadsEvent pick (edges q) (old q)) →
    ∃k, ReadBatch side pick s (qs.map fun q => shells (edges q)) t (qs.map fun q => (items q).out) k ∧
      k≤batchCost qs.length

variable {side : Bool} {cur stop : Word} {s t : Mem} {qs : List Point}
  {old : Point→Option OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {work : ℕ}

theorem batchIds_flat (old : Point→Option OwnerPair) (items : Point→Binding) (qs : List Point) :
    batchIds old items qs=qs.reverse.flatMap (fun q => (items q).ids (old q)) := by
  induction qs <;> simp_all [batchIds]

theorem batchIds_length (old : Point→Option OwnerPair) (items : Point→Binding) (qs : List Point) :
    (batchIds old items qs).length=qs.length+3*(qs.filter fun q => (old q).isNone).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [batchIds,List.length_append,ih]
    cases h : old q <;> simp [Binding.ids,OwnerPair.ids,h] <;> omega

theorem BatchResult.size (pass : BatchResult side cur stop s qs edges old t items work) :
    t.size=s.size+qs.length+3*(qs.filter fun q => (old q).isNone).length := by
  have card := pass.alloc.size
  rw [batchIds_length,←Nat.add_assoc] at card
  exact card

theorem batchIds_congr {items' : Point→Binding} (eq : ∀q∈qs,items q=items' q) :
    batchIds old items qs=batchIds old items' qs := by
  rw [batchIds_flat,batchIds_flat]
  exact List.flatMap_congr (fun q h => by rw [eq q (List.mem_reverse.mp h)])

theorem cross_batch (s : Mem) (side : Bool) (distinct : qs.Nodup)
    (input : ∀q∈qs,CrossEntry s.heap cur stop q (edges q) (old q)) :
    ∃t items work,BatchResult side cur stop s qs edges old t items work := by
  induction qs generalizing s with
  | nil =>
    exact ⟨s,fun _ => ⟨⟨0,0,0⟩,⟨0,0,none⟩⟩,1,.done s,by simp [batchCost],.nil,(fun _ h => by cases h),
      fun _ _ => ⟨1,.done s,by simp [batchCost]⟩⟩
  | cons q qs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨u,b,a,step,cost,al,good,again⟩ := cross_step_using s side (input q List.mem_cons_self)
    obtain ⟨t,items,k,result⟩ := ih u nd (fun x m => (input x (.tail _ m)).allocated al)
    let out := Function.update items q b
    have self : out q=b := Function.update_self ..
    have kept : ∀x∈qs,out x=items x :=
      fun x m => Function.update_of_ne (show x≠q from fun h => away (h ▸ m)) _ _
    refine ⟨t,out,a+1+k,?_,?_,?_,?_,?_⟩
    · have eq : qs.map (fun x => (out x).out)=qs.map (fun x => (items x).out) :=
        List.map_congr_left (fun x m => by simp only [kept x m])
      rw [List.map_cons,List.map_cons,self,eq]
      exact .more step result.run
    · have h := result.bill
      rw [List.length_cons,batchCost,Nat.mul_add,Nat.mul_one]
      unfold batchCost at h
      omega
    · rw [batchIds,self,batchIds_congr kept]
      exact append_allocations al result.alloc
    · intro x m
      rcases List.mem_cons.mp m with rfl|hx
      · rw [self];exact good.allocated result.alloc
      · rw [kept x hx];exact result.data x hx
    · intro pick read_
      obtain ⟨a',first,limit⟩ := again pick (read_ q List.mem_cons_self)
      obtain ⟨k',tail,cap⟩ := result.replay pick (fun x m => read_ x (.tail _ m))
      have eq : qs.map (fun x => (out x).out)=qs.map (fun x => (items x).out) :=
        List.map_congr_left (fun x m => by simp only [kept x m])
      rw [List.map_cons,List.map_cons,self,eq]
      refine ⟨_,.more first tail,?_⟩
      rw [List.length_cons,batchCost,Nat.mul_add,Nat.mul_one]
      unfold batchCost at cap
      omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
