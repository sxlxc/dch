module

public import DCH.Merger.Machine.BridgeCaptureKeys
public import DCH.Merger.Machine.BridgeGeneralBudget

/-! Materialize the bounded saved lookup table from the old pivot's links
before splicing. Its keys, endpoint liveness and separation on both new
source threads follow from the archived bridge descriptions. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice BypassTable
open Publish (Allocated)
open scoped Classical

def nearAt (pre post : List Cell) (left : Bool) := if left then post.head? else pre.getLast?

theorem near_geometry {V T : Finset Point} {v : SpliceView} (h : v.Valid V T) {pre post : List Cell} {p : Cell}
    (pts : (pre++p::post).map Cell.point=UpperChain V) (old : p.point=v.old) (l : Bool) :
    ((nearAt pre post l).map Cell.point)=chosen v l := by
  let a := pre.map Cell.point
  let b := post.map Cell.point
  have same : a++v.old::b=(v.prefixPart++v.leftEnd.toList)++v.old::(v.rightEnd.toList++v.suffixPart) := by
    simpa only [a,b,List.map_append,List.map_cons,old,SpliceView.oldList,List.append_assoc,List.cons_append,List.nil_append]
      using pts.trans h.before.canonical.symm
  have increasing := upperChain_increasing V
  rw [←pts,List.map_append,List.map_cons,old] at increasing
  obtain ⟨_,aft,bef⟩ := List.pairwise_append.mp increasing
  have outA : v.old∉a := fun m => (bef _ m _ List.mem_cons_self).false
  have outB : v.old∉b := fun m => ((List.pairwise_cons.mp aft).1 _ m).false
  obtain ⟨before,_,after_⟩ := (List.append_cons_inj_of_notMem outA outB).mp same
  cases l
  · change pre.getLast?.map Cell.point=v.leftEnd
    rw [←List.getLast?_map,show pre.map Cell.point=a from rfl,before]
    cases eq : v.leftEnd <;> simp [h.left,eq]
  · change post.head?.map Cell.point=v.rightEnd
    rw [←List.head?_map,show post.map Cell.point=b from rfl,after_]
    cases eq : v.rightEnd <;> simp [h.right,eq]

private theorem offer_mem {p a : Cell} {b : Option Cell} {ed : Bool} {x : Cell×Cell} (m : offer ed p a b=some x) :
    x.1=a ∧ b=some x.2 ∧ a.addr≠x.2.addr := by
  obtain ⟨c,rfl,hit⟩ := Option.bind_eq_some_iff.mp m
  split at hit
  next => contradiction
  next ne =>
    obtain rfl := Option.some.inj hit
    exact ⟨rfl,rfl,fun eq => ne (.inl eq)⟩

theorem Members.offered {xs d p near rs} (cs : Members xs d p near rs) {i : Stage} {x : Cell×Cell}
    (mem : proposal p near rs i=some x) : x.1∈xs (owner d i) ∧ x.2∈xs (owner d i) ∧ x.1.addr≠x.2.addr := by
  obtain ⟨r,e,hit⟩ := Option.bind_eq_some_iff.mp mem
  obtain ⟨a,b,c⟩ := cs.rows _ _ e
  obtain ⟨l,ed⟩ := i
  cases ed
  · obtain ⟨same,to_,ne⟩ := offer_mem (show offer false p r.fixed (some r.contact)=some x from hit)
    exact ⟨same ▸ b,Option.some.inj to_ ▸ c,same ▸ ne⟩
  · obtain ⟨same,to_,ne⟩ := offer_mem (show offer true p r.edited (near l)=some x from hit)
    exact ⟨same ▸ a,cs.near l _ to_,same ▸ ne⟩

theorem pair_length (d g : Bool) (p near rs) (steps : List Stage) : (pairs d p near rs g steps).length≤steps.length := by
  induction steps with
  | nil => rfl
  | cons i is ih =>
    have len : (proposal p near rs i).toList.length≤1 := by cases proposal p near rs i <;> simp
    simp only [pairs,List.length_append,List.length_cons]
    split
    · exact Nat.add_le_add ih len
    · simpa only [List.length_nil,Nat.add_zero] using ih.trans (Nat.le_succ _)

def patched (xs : Bool→List Cell) (d : Bool) (pre fresh post : List Cell) (g : Bool) :=
  if g=d then pre++fresh++post else xs g

/-- On the edited side the machine rejects the removed shell by address, and
takes its destination from the predecessor or successor saved at entry. -/
theorem offered_survives {xs d p pre post rs g i ab}
    (cut : xs d=pre++p::post) (cs : Members xs d p (nearAt pre post) rs)
    (owner_ : g=owner d i) (hit : proposal p (nearAt pre post) rs i=some ab) (packet : List Cell) :
    ab.1∈patched xs d pre packet post g ∧ ab.2∈patched xs d pre packet post g := by
  obtain ⟨one,two,_⟩ := cs.offered hit
  rcases i with ⟨side,edited⟩
  cases edited
  · have diff : g≠d := by simpa [owner] using (show g=(!d) from owner_) |>.trans_ne (by cases d <;> decide)
    simp only [patched,diff,ite_false]
    exact owner_ ▸ And.intro one two
  · have same : g=d := owner_
    rw [same]
    obtain ⟨r,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    change offer true p r.edited (nearAt pre post side)=some ab at eq
    obtain ⟨z,near,formed⟩ := Option.bind_eq_some_iff.mp eq
    split at formed
    next => contradiction
    next ne =>
      obtain rfl := Option.some.inj formed
      have different : r.edited≠p := fun equal => ne (.inr ⟨rfl,congrArg Cell.addr equal⟩)
      have origin := (List.mem_append.mp (cut ▸ one)).imp_right (fun m => (List.mem_cons.mp m).resolve_left different)
      have dest : z∈pre ∨ z∈post := by
        cases side
        · exact .inl (List.mem_of_mem_getLast? near)
        · exact .inr (List.mem_of_mem_head? near)
      simp only [patched,ite_true,List.mem_append]
      exact ⟨origin.imp_left Or.inl,dest.imp_left Or.inl⟩

theorem captured_tables_all {I : Inputs} {v : SpliceView} {fresh : List Point} {d : Bool}
    (legal : LegalReplace I d v.old fresh)
    (edit : v.Valid (I.side d).toFinset ((I.replace d v.old fresh).side d).toFinset)
    (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
    (seeds : Bool→Option (IncidentSeed (I.side d).toFinset (I.side (!d)).toFinset v.old))
    (represented : ∀ u,u∈P.rows ↔ ∃ l,seeds l=some u)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (points : ∀ g,(xs g).map Cell.point=UpperChain (I.side g).toFinset)
    (p : Cell) (old : p.point=v.old) (pre post newCells : List Cell) (cut : xs d=pre++p::post)
    (rs : Bool→Option Record) (match_ : ∀ l,slotMatches l (rs l) (seeds l))
    (members : ∀ l,∀ r∈rs l,r.edited∈xs d ∧ r.fixed∈xs (!d) ∧ r.contact∈xs (!d))
    (entries : ∀ l,∀ r∈rs l,r.Stored s.heap)
    (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil) (address : ∀ l,s.reg (reg l)=slot (rs l)) :
    ∃ (t : Mem) (ids : List ℕ) (bank : Bool→List Saved),(capture d).Runs s t (clearBanks.cost+1+passCost d stages) (s.size+4) ∧
      Allocated s.heap t.heap ids ∧ ids.length≤4 ∧
      (∀ g,SavedRows t g (patched xs d pre newCells post g) (bank g)) ∧
      (∀ g,savedPairs (bank g)=P.pairs v d g) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧ (bankIds bank).Perm ids ∧ ∀ k,kept k → t.reg k=s.reg k := by
  let near := nearAt pre post
  have cs : Members xs d p near rs := ⟨cut ▸ List.mem_append_right _ List.mem_cons_self,?_,members⟩
  case refine_1 =>
    intro l c m;rw [cut]
    cases l
    · exact List.mem_append_left _ (List.mem_of_mem_getLast? m)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? m))
  have geom := near_geometry edit (cut ▸ points d) old
  have names (g) := thread_names (threads g) (points g)
  have links := Position.fromThread (cut ▸ threads d)
  have rd : Readable s p near rs := ⟨pivot,nul,address,entries,?_,?_⟩
  case refine_1 => intro l;cases l;exact links.before;exact links.after_
  case refine_2 =>
    intro i pair m
    obtain ⟨one,two,diff⟩ := cs.offered m
    have point (q : Cell) (mem : q∈xs (owner d i)) :=
      mem_upperChain.mp (points _ ▸ List.mem_map_of_mem (f:=Cell.point) mem)
    exact ⟨Chain.hasPayload (threads _).cells one,Chain.hasPayload (threads _).cells two,
      fun eq => diff ((names _ _ one _ two).mpr (upperVertex_x_injective (point _ one) (point _ two) eq))⟩
  obtain ⟨t,ids,bank,run,al,count,rep,model,homes,all_,unchanged⟩ := capture_run_all s d p near rs rd
  have keys := bank_keys P seeds represented old geom match_ cs names model
  refine ⟨t,ids,bank,run,al,count,fun g => ⟨?_,?_,keys g ▸ P.separated edit (List.mem_toFinset.mpr legal.present) d g,
    rep.dirs g,rep.heads g⟩,keys,homes,all_,unchanged⟩
  · have len := congrArg List.length (model g)
    simp only [List.length_map] at len
    exact len ▸ (pair_length d g p near rs stages).trans (by decide)
  · intro e m
    have seen := List.mem_map_of_mem (f:=savedCells) m
    rw [model g] at seen
    obtain ⟨i,_,owner_,hit⟩ := (pairs_mem _ _ _ _ _ _ _).mp seen
    exact offered_survives cut cs owner_ hit newCells

theorem captured_tables {I : Inputs} {v : SpliceView} {fresh : List Point} {d : Bool}
    (legal : LegalReplace I d v.old fresh)
    (edit : v.Valid (I.side d).toFinset ((I.replace d v.old fresh).side d).toFinset)
    (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
    (seeds : Bool→Option (IncidentSeed (I.side d).toFinset (I.side (!d)).toFinset v.old))
    (represented : ∀ u,u∈P.rows ↔ ∃ l,seeds l=some u)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (points : ∀ g,(xs g).map Cell.point=UpperChain (I.side g).toFinset)
    (p : Cell) (old : p.point=v.old) (pre post newCells : List Cell) (cut : xs d=pre++p::post)
    (rs : Bool→Option Record) (match_ : ∀ l,slotMatches l (rs l) (seeds l))
    (members : ∀ l,∀ r∈rs l,r.edited∈xs d ∧ r.fixed∈xs (!d) ∧ r.contact∈xs (!d))
    (entries : ∀ l,∀ r∈rs l,r.Stored s.heap)
    (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil) (address : ∀ l,s.reg (reg l)=slot (rs l)) :
    ∃ (t : Mem) (ids : List ℕ) (bank : Bool→List Saved),(capture d).Runs s t (clearBanks.cost+1+passCost d stages) (s.size+4) ∧
      Allocated s.heap t.heap ids ∧ ids.length≤4 ∧
      (∀ g,SavedRows t g (patched xs d pre newCells post g) (bank g)) ∧
      (∀ g,savedPairs (bank g)=P.pairs v d g) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧ ∀ k,kept k → t.reg k=s.reg k := by
  obtain ⟨t,ids,bank,run,al,count,alive,keys,homes,_,keep⟩ := captured_tables_all legal edit P seeds represented s xs roots threads points
    p old pre post newCells cut rs match_ members entries pivot nul address
  exact ⟨t,ids,bank,run,al,count,alive,keys,homes,keep⟩

end DCH.Merger.Physical.BridgeCode.Capture
