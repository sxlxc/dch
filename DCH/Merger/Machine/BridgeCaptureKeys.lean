module

public import DCH.Merger.Machine.BridgeCapture

/-! Interpret the old descriptors read by the four fixed capture stages.
Shell equality on one source is point equality. Thus the native tests
for a missing, deleted or coincident endpoint implement the exact key set
used by the general search accounting. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice BypassTable
open scoped Classical

def coords (ab : Cell×Cell) := (ab.1.point,ab.2.point)

def face {V S p} : IncidentSeed V S p → Bool | .left .. => true | .right .. => false
def sourcePoint {V S p} : IncidentSeed V S p → Point | .left _ a _ .. => a | .right _ _ b .. => b

def Matches {V S pivot} (left : Bool) (r : Record) (u : IncidentSeed V S pivot) : Prop :=
  left=face u ∧ r.edited.point=sourcePoint u ∧ (r.fixed.point,r.contact.point)=u.fixedPair

def slotMatches {V S pivot} (left : Bool) (r : Option Record) (seed : Option (IncidentSeed V S pivot)) :=
  match r,seed with
  | none,none => True
  | some row,some u => Matches left row u
  | _,_ => False

def named (cells : List Cell) := ∀ a∈cells,∀ b∈cells, a.addr=b.addr ↔ a.point=b.point

theorem thread_names {s : Mem} {root S xs} (thread : Thread s.heap root xs) (points : xs.map Cell.point=UpperChain S) : named xs := by
  have ids := (List.nodup_cons.mp thread.unique).2
  have unique : (xs.map Cell.point).Nodup := points ▸ (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  have ia := (List.nodup_map_iff_inj_on ids.of_map).mp ids
  have ip := (List.nodup_map_iff_inj_on unique.of_map).mp unique
  intro a ma b mb
  exact ⟨fun h => congrArg Cell.point (ia _ ma _ mb h),fun h => congrArg Cell.addr (ip _ ma _ mb h)⟩

structure Members (xs : Bool→List Cell) (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) : Prop where
  pivot : p∈xs d
  near : ∀ l,∀ c∈near l,c∈xs d
  rows : ∀ l,∀ r∈rs l,r.edited∈xs d ∧ r.fixed∈xs (!d) ∧ r.contact∈xs (!d)

def chosen (v : SpliceView) (left : Bool) := if left then v.rightEnd else v.leftEnd

def normalize (o : Option (Point×Point)) := o.filter (fun k => k.1≠k.2)

def seedKey {V S p} (v : SpliceView) (ed : Bool) (o : Option (IncidentSeed V S p)) :=
  normalize (o.bind (fun u => if ed then u.editedPair v else some u.fixedPair))

private theorem edited_key {V S pivot} (v : SpliceView) (u : IncidentSeed V S pivot) :
    u.editedPair v=if sourcePoint u=v.old then none else (chosen v (face u)).map (sourcePoint u,·) := by cases u <;> rfl

theorem proposal_key {V S} {v : SpliceView} {p : Cell} {near rs xs d}
    (old : p.point=v.old) (neighbors : ∀ l,(near l).map Cell.point=chosen v l)
    (seeds : Bool→Option (IncidentSeed V S v.old)) (match_ : ∀ l,slotMatches l (rs l) (seeds l))
    (cells : Members xs d p near rs) (names : ∀ g,named (xs g)) (i : Stage) :
    (proposal p near rs i).map coords=seedKey v i.2 (seeds i.1) := by
  obtain ⟨l,ed⟩ := i
  cases row : rs l with
  | none =>
    cases seed : seeds l with
    | none => simp [proposal,proposed,seedKey,normalize,row]
    | some u => exact (show False by simpa [row,seed,slotMatches] using match_ l).elim
  | some r =>
    cases seed : seeds l with
    | none => exact (show False by simpa [row,seed,slotMatches] using match_ l).elim
    | some u =>
      obtain ⟨side,edited,pair⟩ : Matches l r u := by simpa only [row,seed,slotMatches] using match_ l
      obtain ⟨rm,fm,cm⟩ := cells.rows _ _ row
      cases ed with
      | false =>
        have eq := names (!d) _ fm _ cm
        by_cases same : r.fixed.point=r.contact.point <;>
          simp [proposal,proposed,offer,row,coords,normalize,seedKey,←pair,eq,same,Option.filter_some]
      | true =>
        have view : chosen v (face u)=(near l).map Cell.point := side ▸ (neighbors l).symm
        have eq := names d _ rm _ cells.pivot
        simp only [proposal,proposed,row,seedKey,Option.bind_some,ite_true,edited_key,view,←edited,←old]
        cases near_ : near l with
        | none => by_cases same : r.edited.point=p.point <;> simp [offer,normalize,same]
        | some c =>
          have same := names d _ rm _ (cells.near _ _ near_)
          by_cases a : r.edited.point=p.point <;> by_cases b : r.edited.point=c.point <;>
            simp_all [offer,coords,normalize,Option.filter_some]

theorem pairs_mem (d g : Bool) (p : Cell) (near rs) (is : List Stage) (ab : Cell×Cell) :
    ab∈pairs d p near rs g is ↔ ∃ i∈is,g=owner d i ∧ proposal p near rs i=some ab := by
  induction is with
  | nil => simp [pairs]
  | cons i rest ih =>
    simp only [pairs,List.mem_append,ih,List.mem_cons]
    by_cases h : g=owner d i <;> simp only [h,ite_true,ite_false,Option.mem_toList,List.not_mem_nil,or_false] <;> grind

private theorem projected {out : Bool→List Saved} {p near rs d} (model : ∀ g,(out g).map savedCells=pairs d p near rs g stages)
    (g : Bool) (k : Point×Point) : k∈savedPairs (out g) ↔ ∃ i : Stage,g=owner d i ∧ (proposal p near rs i).map coords=some k := by
  have keys : (out g).map Saved.pair=((out g).map savedCells).map coords := by rw [List.map_map];rfl
  rw [savedPairs,List.mem_toFinset,keys,model g,List.mem_map]
  constructor
  · rintro ⟨w,mem,rfl⟩
    obtain ⟨i,_,side,raw⟩ := (pairs_mem _ _ _ _ _ _ _).mp mem
    exact ⟨i,side,by simp [raw]⟩
  · rintro ⟨i,side,m⟩
    obtain ⟨w,h,eq⟩ := Option.map_eq_some_iff.mp m
    exact ⟨w,(pairs_mem _ _ _ _ _ _ _).mpr ⟨i,by obtain ⟨a,b⟩ := i;cases a <;> cases b <;> decide,side,h⟩,eq⟩

/-- The keys physically produced by capture equal the geometrically
defined keys, including missing and degenerate proposals from either incident slot. -/
theorem bank_keys {V S} {v : SpliceView} {p near rs xs d} (P : SeedPacket V S v.old)
    (seeds : Bool→Option (IncidentSeed V S v.old)) (represented : ∀ u,u∈P.rows ↔ ∃ l,seeds l=some u)
    (old : p.point=v.old) (neighbors : ∀ l,(near l).map Cell.point=chosen v l)
    (match_ : ∀ l,slotMatches l (rs l) (seeds l)) (cells : Members xs d p near rs) (names : ∀ g,named (xs g))
    {out : Bool→List Saved} (model : ∀ g,(out g).map savedCells=pairs d p near rs g stages) (g : Bool) :
    savedPairs (out g)=P.pairs v d g := by
  ext k
  rw [projected model g k,SeedPacket.pairs,Finset.mem_filter]
  simp only [proposal_key old neighbors seeds match_ cells names]
  by_cases same : g=d
  · subst g
    simp only [ite_true,SeedPacket.edited,List.mem_toFinset,List.mem_filterMap]
    constructor
    · rintro ⟨⟨l,e⟩,side,key⟩
      cases e with
      | false => simp [owner] at side
      | true =>
        have ⟨present,ne⟩ := Option.filter_eq_some_iff.mp key
        obtain ⟨u,entry,hit⟩ := Option.bind_eq_some_iff.mp present
        exact ⟨⟨u,(represented u).mpr ⟨l,entry⟩,hit⟩,of_decide_eq_true ne⟩
    · rintro ⟨⟨u,m,hit⟩,ne⟩
      obtain ⟨l,entry⟩ := (represented u).mp m
      exact ⟨(l,true),rfl,by simp [seedKey,normalize,entry,hit,ne]⟩
  · have opposite : g=(!d) := by cases g <;> cases d <;> simp_all
    simp only [same,ite_false,SeedPacket.fixed,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨l,e⟩,side,key⟩
      cases e with
      | true => exact (same side).elim
      | false =>
        have ⟨present,ne⟩ := Option.filter_eq_some_iff.mp key
        obtain ⟨u,entry,hit⟩ := Option.bind_eq_some_iff.mp present
        exact ⟨⟨u,(represented u).mpr ⟨l,entry⟩,Option.some.inj hit⟩,of_decide_eq_true ne⟩
    · rintro ⟨⟨u,m,rfl⟩,ne⟩
      obtain ⟨l,entry⟩ := (represented u).mp m
      exact ⟨(l,false),opposite,by simp [seedKey,normalize,entry,ne]⟩

end DCH.Merger.Physical.BridgeCode.Capture
