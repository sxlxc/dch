module

public import DCH.JoinDelete.ExtractorRebuild
public import DCH.Merger.Machine.IndexedState
public import DCH.Merger.Machine.FragmentLoop
import Mathlib.Tactic

/-! Reclaim a retired Join–Delete merger. The source threads enumerate
the handles, and their backlinks identify the private row to release.
Only handles and the three headers are removed from the shared heap. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.Reclaim
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode
open SharedHandle (Creation.Ready)
open ExtractorMove (Local)
open scoped Classical

def erased (h : Storage) (ids : List ℕ) := ids.foldl (fun k i => k.erase i) h

theorem erase_keys (h : Storage) (ids : List ℕ) :
    (erased h ids).keys=h.keys \ ids.toFinset := by
  ext i
  rw [Finmap.mem_keys,←Finmap.lookup_isSome,erased,MergerOutput.erased_lookup]
  by_cases hit : i∈ids <;> simp [hit,Finmap.lookup_isSome,Finmap.mem_keys]

def privateRows (dir l r : ℕ) (loc : Point → ℕ) (A B : List Cell) :=
  ((A++B).map (fun c => loc c.point))++[l,r,dir]

private def Rows (h : Storage) (loc : Point → ℕ) : List Cell → Prop
  | [] => True
  | c::xs => ∃ row, h.lookup c.addr=some row ∧ row 1=head xs ∧ row 2=.ptr (loc c.point) ∧ Rows h loc xs

private theorem rows_of {h loc xs} (chain : Chain h 1 xs)
    (links : ∀ c∈xs, FingerTree.Code.read h c.addr 2=some (.ptr (loc c.point))) : Rows h loc xs := by
  induction xs with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨r,lk,_,tail,_,cs⟩ := chain
    exact ⟨r,lk,tail,by simpa [FingerTree.Code.read,lk] using links c List.mem_cons_self,ih cs (fun v hv => links v (.tail _ hv))⟩

private theorem rows_erase {h loc xs} (stored : Rows h loc xs) {ids : List ℕ}
    (apart : (xs.map Cell.addr).Disjoint ids) : Rows (erased h ids) loc xs := by
  induction xs with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨r,lk,t,handle,tail⟩ := stored
    exact ⟨r,by rw [erased,MergerOutput.erased_lookup,ite_eq_right (show c.addr ∉ ids from apart List.mem_cons_self)]; exact lk,t,handle,
      ih tail (fun _ h => apart (.tail _ h))⟩

def next : Fragment := .straight [.read 0 2 3,.read 0 1 0,.release 3]
def scan := next.repeatUntil 0 2
def loop : Routine 10 9 := ⟨scan.length,scan.first,scan.code⟩

private theorem scan_runs (xs : List Cell) (loc : Point→ℕ) (m : Memory) (stored : Rows m.heap loc xs)
    (input : m.regs 0=head xs) (zero : m.regs 2=.nil)
    (live : ∀ c∈xs,loc c.point∈m.heap.keys) (nd : (xs.map (fun c => loc c.point)).Nodup)
    (apart : (xs.map Cell.addr).Disjoint (xs.map (fun c => loc c.point))) :
    ∃ n, scan.Runs m n (6*xs.length+1) m.heap.keys.card ∧ n.heap=erased m.heap (xs.map (fun c => loc c.point)) ∧
      ∀ j : Fin 10,j≠0 → j≠3 → n.regs j=m.regs j := by
  induction xs generalizing m with
  | nil => exact ⟨m,Fragment.empty next 0 2 m (input.trans zero.symm),rfl,fun _ _ _ => rfl⟩
  | cons c xs ih =>
    obtain ⟨r,lk,rest,id,rs⟩ := stored
    let h := m.heap.erase (loc c.point)
    let u : Memory := ⟨Function.update (Function.update m.regs 3 (.ptr (loc c.point))) 0 (head xs),h⟩
    have alive := live c List.mem_cons_self
    have part : runOps m [.read 0 2 3,.read 0 1 0,.release 3]=some u := by
      simp [runOps,Op.apply,input,head,lk,id,rest,Finmap.mem_keys.mp alive,u,h,Function.update]
    have warp := Fragment.straight_run part
    have tt : next.Runs m u 4 m.heap.keys.card := by simpa [next,Op.allocations] using warp
    have remain : Rows h loc xs := rows_erase (ids:=[loc c.point]) rs (fun i sh mem => by
      obtain rfl := List.mem_singleton.mp mem; exact apart (.tail _ sh) List.mem_cons_self)
    obtain ⟨n,run,heap,regs⟩ := ih u remain (by simp [u]) zero (by
      intro z hz
      have neq : loc z.point≠loc c.point := fun eq => (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨z,hz,eq⟩)
      change loc z.point∈(m.heap.erase _).keys
      rw [Finmap.keys_erase];exact Finset.mem_erase.mpr ⟨neq,live z (.tail _ hz)⟩)
      (List.nodup_cons.mp nd).2 (fun _ x y => apart (.tail _ x) (.tail _ y))
    have size : u.heap.keys.card ≤ m.heap.keys.card := by change (m.heap.erase _).keys.card≤_;rw [Finmap.keys_erase];exact Finset.card_erase_le
    refine ⟨n,(Fragment.again next 0 2 (by simp [input,zero,head]) tt run).weaken ?_ (by simp [size]),heap,?_⟩
    · simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
    · intro j a b
      exact (regs j a b).trans (by simp [u,Function.update_of_ne a,Function.update_of_ne b])

/-- A header can be shared in a degenerate representation. Guard the
first two releases so that each address is freed exactly once. -/
def release (i : Fin 10) : Routine 10 9 := ⟨2,0,fun l => if l=0 then .release i 1 else .halt⟩
def except (i j : Fin 10) (P : Routine 10 9) : Routine 10 9 := .branch (.equal i j) (.skip ..) P
def headers := Routine.seq 0 (except 6 7 (except 6 9 (release 6)))
  (.seq 0 (except 7 9 (release 7)) (release 9))

private theorem free (m : Local) (i : Fin 10) (a : ℕ) (arg : m.reg i=.ptr a) (live : a∈m.heap.keys) :
    (release i).Runs m {m with heap:=m.heap.erase a} 1 m.size := by
  have st : (release i).machine.step ((release i).state (release i).first m)=some ((release i).state (1 : Fin 2) {m with heap:=m.heap.erase a}) := by
    simp [release,Routine.machine,Routine.state,PointerMachine.step,arg,Finmap.mem_keys.mp live]
  refine ⟨(1 : Fin 2),rfl,(Flow.Trace.step st (.refl _)).weaken le_rfl ?_⟩
  change max m.heap.keys.card (m.heap.erase a).keys.card≤m.heap.keys.card
  rw [Finmap.keys_erase]; simp [Finset.card_erase_le]

private theorem headers_run (m : Local) (l r d : ℕ) (pl : m.reg 6=.ptr l) (pr : m.reg 7=.ptr r) (pd : m.reg 9=.ptr d)
    (live : ∀ i ∈ [l,r,d],i∈m.heap.keys) :
    ∃ n, headers.Runs m n 8 m.size ∧ n.heap=erased m.heap [l,r,d] := by
  let h := if l=r ∨ l=d then m.heap else m.heap.erase l
  let u : Local := {m with heap:=h}
  let k := if r=d then h else h.erase r
  let v : Local := {u with heap:=k}
  have yes {P : Routine 10 9} {s : Local} {i j : Fin 10} (eq : s.reg i=s.reg j) :
      (except i j P).Runs s s 1 s.size := (Routine.branch_runs (Q:=P)
        (show (Comparison.equal i j).target s=some true by simp [Comparison.target,eq]) (Routine.skip_runs s)).mono le_rfl (by simp)
  have no {P : Routine 10 9} {s t : Local} {i j : Fin 10} {n cap} (ne : s.reg i≠s.reg j) (run : P.Runs s t n cap) :
      (except i j P).Runs s t (n+1) cap := (Routine.branch_runs (P:=Routine.skip 10 9)
        (show (Comparison.equal i j).target s=some false by simp [Comparison.target,ne]) run).mono le_rfl (max_le run.input_size le_rfl)
  have first : (except 6 7 (except 6 9 (release 6))).Runs m u 3 m.size := by
    by_cases a : l=r
    · simpa [u,h,a] using (yes (P:=except 6 9 (release 6)) (pl.trans (a ▸ pr.symm))).mono (show 1≤3 by decide) le_rfl
    have diff : m.reg 6≠m.reg 7 := by simp [pl,pr,a]
    by_cases b : l=d
    · simpa [u,h,b] using (no diff (yes (P:=release 6) (pl.trans (b ▸ pd.symm)))).mono (show 2≤3 by decide) le_rfl
    · simpa [u,h,a,b] using no diff (no (show m.reg 6≠m.reg 9 by simp [pl,pd,b]) (free m 6 l pl (live _ (by simp))))
  have rh : r∈h.keys := by by_cases eq : l=r ∨ l=d <;> simp [h,eq,Finmap.keys_erase,live r (by simp),show ¬(l=r ∨ l=d) → r≠l from fun a er => a (.inl er.symm)]
  have dh : d∈h.keys := by by_cases e : l=r ∨ l=d <;> simp [h,e,Finmap.keys_erase,live d (by simp),show ¬(l=r ∨ l=d) → d≠l from fun a er => a (.inr er.symm)]
  have second : (except 7 9 (release 7)).Runs u v 2 u.size := by
    by_cases eq : r=d
    · simpa [v,k,eq] using (yes (P:=release 7) (show u.reg 7=u.reg 9 from pr.trans (eq ▸ pd.symm))).mono (show 1≤2 by decide) le_rfl
    · simpa [v,k,eq] using no (show u.reg 7≠u.reg 9 by simp [u,pr,pd,eq]) (free u 7 r pr rh)
  have dk : d∈k.keys := by by_cases e : r=d <;> simp_all [k,Finmap.keys_erase,Ne.symm]
  have third := free v 9 d pd dk
  refine ⟨_,(Routine.seq_runs 0 first (Routine.seq_runs 0 second third)).mono (by decide) (by
    have a := first.output_size;have b := second.output_size;omega),?_⟩
  change k.erase d=_
  have dup (g : Storage) (a : ℕ) : (g.erase a).erase a=g.erase a := by
    apply Finmap.ext_lookup; intro i; by_cases e : i=a
    · subst i; simp
    · rw [Finmap.lookup_erase_ne e]
  have redundant (g : Storage) (a b : ℕ) : ((g.erase a).erase b).erase a=(g.erase b).erase a := by
    apply Finmap.ext_lookup; intro i
    by_cases e : i=a
    · subst i; simp
    by_cases f : i=b
    · subst i; simp [Finmap.lookup_erase_ne e]
    · simp [Finmap.lookup_erase_ne e,Finmap.lookup_erase_ne f]
  by_cases a : l=r
  · subst l; by_cases c : r=d
    · subst r;simp [erased,k,h,dup]
    · simp [erased,k,h,c,dup]
  · by_cases b : l=d
    · subst l
      have c : r≠d := Ne.symm a
      simp [erased,k,h,c,redundant]
    · by_cases c : r=d
      · subst r;simp [erased,k,h,b,dup]
      · simp [erased,k,h,a,b,c]

def loadHeads : Script 10 9 := ops [.read 9 3 6,.read 9 4 7,.read 6 1 0,.read 7 1 1,.assignment (.clear 2)]
def rightHead : Script 10 9 := assign (.copy 1 0)
def program : Routine 10 9 := .seq 0 (loadHeads.code 0) (.seq 0 loop (.seq 0 (rightHead.code 0) (.seq 0 loop headers)))

/-- Every surviving row has its exact old contents. In particular the
caller retains its base records, both source lists and its published hull.
The release code reads both list heads from the permanent merger directory. -/
theorem program_runs (m : Local) {I dir l r A B es}
    (ready : SharedHandle.Creation.Ready ⟨m.reg,m.heap⟩ I dir l r A B es)
    (unique : ((A++B).map Cell.point).Nodup) :
    let loc := SharedHandle.Alignment.locate es
    let gone := privateRows dir l r loc A B
    ∃ n, program.Runs m n (6*(A.length+B.length)+26) m.size ∧ n.heap=erased m.heap gone ∧
      n.size+gone.toFinset.card=m.size ∧
      ∀ i,n.heap.lookup i=if i∈gone then none else m.heap.lookup i := by
  let loc := SharedHandle.Alignment.locate es
  let handles (ys : List Cell) := ys.map (fun c => loc c.point)
  let ids := handles A ++ handles B
  have hc : ids=handles (A++B) := by simp [ids,handles]
  let parent := ready.roots
  let idx := ready.indexed
  have links (d : Bool) (c : Cell) (hc : c∈if d then B else A) :
      FingerTree.Code.read m.heap c.addr 2=some (.ptr (loc c.point)) := by
    obtain ⟨e,mem,side,_,loc_⟩ := ready.members hc
    change FingerTree.Code.read m.heap c.addr 2=some (.ptr (SharedHandle.Alignment.locate es c.point))
    rw [loc_]; exact (ready.refs e mem).2.1 d c side
  have nd : ids.Nodup := by
    rw [hc]; change ((A++B).map (fun c => loc c.point)).Nodup
    simp only [List.Nodup,List.pairwise_map] at unique ⊢
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb ne eq
    exact ne (idx.uniqueHandle _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) eq)
  have safe : (SharedHandle.Alignment.addresses A B).Disjoint ids := by
    intro i sh mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hc ▸ mem)
    apply idx.separate _ (List.mem_map_of_mem hq)
    change loc q.point∈_; rw [eq];exact sh
  have notHandle (i : ℕ) (hi : i∈[l,r,dir]) : i∉ids := by
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hc ▸ mem)
    obtain ⟨nl,nr,nd⟩ := idx.privateHeaders _ (List.mem_map_of_mem hq)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h|h|h <;> first | exact nl (eq.trans h) | exact nr (eq.trans h) | exact nd (eq.trans h)
  have present : ∀ i∈ids,i∈m.heap.keys := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (hc ▸ hi)
    obtain ⟨_,lk,_⟩ := fetch ((idx.refs _ (List.mem_map_of_mem hq)).2.2.1)
    exact Finmap.mem_of_lookup_eq_some lk
  have hdrLive (i : ℕ) (hi : i∈[l,r,dir]) : i∈m.heap.keys := by
    have live {a f w} (rd : FingerTree.Code.read m.heap a f=some w) : a∈m.heap.keys := by
      obtain ⟨_,lk,_⟩ := fetch rd;exact Finmap.mem_of_lookup_eq_some lk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact live parent.leftSource.forward.1
    · exact live parent.rightSource.forward.1
    · exact live parent.leftHeader
  have hleft : FingerTree.Code.read m.heap l 1=some (head A) := by cases A <;> exact parent.leftSource.forward.1
  have hright : FingerTree.Code.read m.heap r 1=some (head B) := by cases B <;> exact parent.rightSource.forward.1
  obtain ⟨drow,dl,d3⟩ := fetch parent.leftHeader
  have d4 : drow 4=.ptr r := by simpa [FingerTree.Code.read,dl] using parent.rightHeader
  obtain ⟨lrow,ll,l1⟩ := fetch hleft
  obtain ⟨rrow,rl,r1⟩ := fetch hright
  let z := ((((m.put 6 (.ptr l)).put 7 (.ptr r)).put 0 (head A)).put 1 (head B)).put 2 .nil
  have init : loadHeads.exec m=some z := by
    have root : m.reg 9=.ptr dir := parent.current
    simp [loadHeads,ops,Script.exec,Atom.exec,Assignment.eval,root,dl,d3,d4,ll,rl,l1,r1,z,Store.put,Function.update]
  let start : Memory := ⟨z.reg,z.heap⟩
  have split := List.nodup_append.mp nd
  have leftRows := rows_of parent.leftSource.cells (links false)
  have rightRows := rows_of parent.rightSource.cells (links true)
  obtain ⟨a,runA,heapA,regsA⟩ := scan_runs A loc start leftRows (by simp [start,z,Store.put,Function.update]) (by simp [start,z,Store.put])
    (fun c mem => present _ (List.mem_append_left _ (List.mem_map_of_mem (f:=fun c => loc c.point) mem))) split.1 (by
      intro i sh hh
      exact safe (by simpa [SharedHandle.Alignment.addresses] using List.mem_append_left (B.map Cell.addr) sh) (List.mem_append_left _ hh))
  let u : Local := ⟨a.regs,a.heap⟩
  have as_ : loop.Runs z u (6*A.length+1) m.size := ⟨scan.last,scan.halt,runA⟩
  let v := u.put 0 (head B)
  have vgo : rightHead.exec u=some v := by
    have arg : u.reg 1=head B := (regsA 1 (by decide) (by decide)).trans (by simp [start,z,Store.put,Function.update])
    simp [rightHead,assign,Script.exec,Atom.exec,Assignment.eval,v,arg]
  have rb : Rows v.heap loc B := by
    change Rows a.heap loc B; rw [heapA]; exact rows_erase rightRows (fun i sh hh => safe
      (by simpa [SharedHandle.Alignment.addresses] using List.mem_append_right (A.map Cell.addr) sh) (List.mem_append_left _ hh))
  let enter_ : Memory := ⟨v.reg,v.heap⟩
  obtain ⟨b,runB,heapB,regsB⟩ := scan_runs B loc enter_ rb (by simp [enter_,v,Store.put]) (by
    change a.regs 2=.nil
    exact (regsA _ (by decide) (by decide)).trans (by simp [start,z,Store.put])) (by
      intro c h
      change loc c.point∈a.heap.keys
      rw [heapA,erase_keys]
      have hh := List.mem_map_of_mem (f:=fun c => loc c.point) h
      exact Finset.mem_sdiff.mpr ⟨present _ (List.mem_append_right _ hh),
        fun bad => split.2.2 _ (List.mem_toFinset.mp bad) _ hh rfl⟩)
    split.2.1 (fun i sh hh => safe
      (by simpa [SharedHandle.Alignment.addresses] using List.mem_append_right (A.map Cell.addr) sh) (List.mem_append_right _ hh))
  let w : Local := ⟨b.regs,b.heap⟩
  have bs_ : loop.Runs v w (6*B.length+1) v.size := ⟨scan.last,scan.halt,runB⟩
  have combined : w.heap=erased m.heap ids := by
    change b.heap = _
    rw [heapB];change erased a.heap (handles B) = _
    rw [heapA];simp [erased,ids,start,z,Store.put,handles]
  have reg (j : Fin 10) (a0 : j≠0) (a3 : j≠3) : w.reg j=z.reg j := by
    change b.regs j=_
    rw [regsB j a0 a3];change (Function.update a.regs 0 (head B)) j=_
    rw [Function.update_of_ne a0,regsA j a0 a3]
  obtain ⟨n,last,hn⟩ := headers_run w l r dir ((reg 6 (by decide) (by decide)).trans (by simp [z,Store.put,Function.update]))
    ((reg 7 (by decide) (by decide)).trans (by simp [z,Store.put,Function.update])) ((reg 9 (by decide) (by decide)).trans parent.current) (by
      intro i hi; rw [combined,erase_keys]; exact Finset.mem_sdiff.mpr ⟨hdrLive i hi,by simpa using notHandle i hi⟩)
  have actual := Routine.seq_runs 0 (loadHeads.sound 0 init).1 (Routine.seq_runs 0 as_ (Routine.seq_runs 0 (rightHead.sound 0 vgo).1 (Routine.seq_runs 0 bs_ last)))
  let gone := privateRows dir l r loc A B
  have hg : n.heap=erased m.heap gone := by rw [hn,combined];simp [gone,privateRows,erased,ids,handles]
  have included : gone.toFinset⊆m.heap.keys := by
    intro i hi
    have all_ : i∈ids++[l,r,dir] := by simpa [gone,privateRows,ids,handles] using List.mem_toFinset.mp hi
    exact (List.mem_append.mp all_).elim (present i) (hdrLive i)
  refine ⟨n,actual.mono ?_ ?_,hg,?_,fun i => hg ▸ MergerOutput.erased_lookup ..⟩
  · change 10+1+(6*A.length+1+1+(1+1+(6*B.length+1+1+8))) ≤ _
    omega
  · have sA := as_.output_size;have sB := bs_.output_size
    change max m.size (max m.size (max u.size (max u.size w.size))) ≤ _
    change w.size≤u.size at sB
    omega
  · change n.heap.keys.card + gone.toFinset.card=m.heap.keys.card
    rw [hg,erase_keys]
    exact Finset.card_sdiff_add_card_eq_card included

theorem operand_bounds {C X : Finset Point} {m : Memory} {dir l r A B es}
    (old : Disjoint C X) (vis : X⊆vertexFinset (C∪X)) (need : needsExtraction C X)
    (cache : SharedHandle.Creation.Ready m (inputsAt false C X) dir l r A B es) :
    ((A++B).map Cell.point).Nodup ∧ A.length+B.length≤2*(vertexFinset C∩vertexFinset (C∪X)).card := by
  have a : A.map Cell.point=UpperChain C := cache.left
  have b : B.map Cell.point=UpperChain X := cache.right
  have lenA := congrArg List.length a
  have lenB := congrArg List.length b
  simp only [List.length_map,chain_length] at lenA lenB
  have capX := Finset.card_le_card (show vertexFinset X⊆X from fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
  let P := vertexFinset C ∩ vertexFinset (C∪X)
  have cp : P⊆C := fun _ h => upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_inter.mp h).1)
  have split : X ∪ P=vertexFinset (C∪X) := (extract_relocate C X old vis).2.1
  have card := Finset.card_union_of_disjoint (old.symm.mono_right cp)
  rw [split] at card
  refine ⟨?_,?_⟩
  · rw [List.map_append,a,b,List.nodup_append]
    refine ⟨(upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e)),
      (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e)),?_⟩
    intro p hp q hq he
    exact Finset.disjoint_left.mp old (upperVertices_subset _ (mem_upperChain.mp hp)) (he ▸ upperVertices_subset _ (mem_upperChain.mp hq))
  · change A.length+B.length≤2*P.card
    unfold needsExtraction at need
    omega

private theorem keep_chain {h k : Storage} {xs : List Cell} (ch : Chain h 1 xs)
    (keep : ∀ c∈xs, k.lookup c.addr=h.lookup c.addr ∧ k.lookup c.base=h.lookup c.base) : Chain k 1 xs := by
  induction xs with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨row,rc,pl,nx,⟨b,bc,x,y⟩,tail⟩ := ch
    obtain ⟨s,t⟩ := keep c List.mem_cons_self
    exact ⟨row,s.trans rc,pl,nx,⟨b,t.trans bc,x,y⟩,ih tail (fun q hq => keep q (.tail _ hq))⟩

def replaceMergerFull (Q : Routine 16 9) : Routine 16 9 := .seq 0 (program.bank 6) (ExtractorMove.rebuildFull Q)
def replaceMerger (Q : Routine 10 9) := replaceMergerFull (Q.bank 6)

set_option maxRecDepth 8192 in
/-- Release the old merger *before* recursively editing the child. The
protected parent shells are then used to drive the existing native
rebuild. The old private records do not accumulate across rebuilds. -/
theorem replaceMergerFull_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep live spent extra cap node owner X outer}
    (child : ExtractorMove.FullChild Q step rep live spent extra cap node owner X outer)
    (d : Directory) (results : ∀ h b, rep h b → ∃ xs, JoinVisibility.HullList d h b.store xs ∧
      FingerTree.Code.read h node 1=some (head xs))
    (m : ExtractorMove.Mem) (a : TraversalState σ) {oldDir oldL oldR A B entries}
    (cache : SharedHandle.Creation.Ready ⟨(Store.base (K:=6) m).reg,m.heap⟩
      (inputsAt false a.store X) oldDir oldL oldR A B entries)
    (childFrame : ∀ k, (∀ i∉privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B,
      k.lookup i=m.heap.lookup i) → rep k a)
    (separate : ∀ c∈outer, ∀ i∈[c.addr,c.base],i∉privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B)
    (view : ExtractorMove.View m.heap outer X owner) (size :
      m.size≤cap+(privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B).toFinset.card)
    (hull : JoinVisibility.HullList d m.heap (a.store∪X) outer)
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store ∩ V
    ∃ (n : ExtractorMove.Mem) (b : TraversalState σ) (left out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      (replaceMergerFull Q).Runs m n ((431+2*extra)*P.card+119*(newlyVisible a.store b.store).length+167+(spent b-spent a))
        (max m.size (cap+2*(3*P.card+(newlyVisible a.store b.store).length)+3)) ∧
      MoveRun step a (extractList a.store X) b ∧ Disjoint b.store V ∧
      V⊆vertexFinset (b.store∪V) ∧ 2*(vertexFinset (b.store∪V)).card≤(vertexFinset b.store).card+3*V.card ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) n).reg,n.heap⟩ (inputsAt false b.store V) dir l r left outer es ∧
      ∀ c∈out, FingerTree.Code.read n.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
        FingerTree.Code.read n.heap c.base 2=some (.ptr owner) := by
  obtain ⟨unique,len⟩ := operand_bounds old visible need cache
  obtain ⟨z,run,_,count,look⟩ := program_runs (Store.base (K:=6) m) cache unique
  let w := z.extend (Store.extra (R:=10) (K:=6) m)
  have reclaim := program.bank_runs (Store.extra (R:=10) (K:=6) m) run
  rw [Store.extend_base] at reclaim
  have safe (c : Cell) (hc : c∈outer) : w.heap.lookup c.addr=m.heap.lookup c.addr ∧ w.heap.lookup c.base=m.heap.lookup c.base := by
    exact ⟨by simpa [w,Store.extend,Store.base,separate c hc c.addr (by simp)] using look c.addr,
      by simpa [w,Store.extend,Store.base,separate c hc c.base (by simp)] using look c.base⟩
  have chain := keep_chain view.chain safe
  have vz : ExtractorMove.View w.heap outer X owner := ⟨chain,fun c hc => by
    obtain ⟨row,lk,link⟩ := view.owns c hc;exact ⟨row,(safe c hc).2.trans lk,link⟩⟩
  have st : rep w.heap a := childFrame _ (fun i hi => by simpa [w,Store.extend,Store.base,hi] using look i)
  have sz : w.size≤cap := by change z.size≤cap;change z.size+_=m.size at count;omega
  obtain ⟨n,b,lst,out,dir,l,r,es,go,spec⟩ := ExtractorMove.rebuildFull_runs child d results w a st vz sz
    ⟨chain,hull.points,hull.handles⟩ old visible need cur own atNode
  exact ⟨n,b,lst,out,dir,l,r,es,(Routine.seq_runs 0 reclaim go).mono (by simp only [Nat.add_mul] at *;omega) le_rfl,spec⟩

theorem replaceMerger_runs {Q : Routine 10 9} {step : PhysicalStep σ} {rep live spent cap node owner X outer}
    (child : ExtractorMove.Child Q step rep live spent cap node owner X outer)
    (d : Directory) (results : ∀ h b, rep h b → ∃ xs, JoinVisibility.HullList d h b.store xs ∧
      FingerTree.Code.read h node 1=some (head xs))
    (m : ExtractorMove.Mem) (a : TraversalState σ) {oldDir oldL oldR A B entries}
    (cache : SharedHandle.Creation.Ready ⟨(Store.base (K:=6) m).reg,m.heap⟩
      (inputsAt false a.store X) oldDir oldL oldR A B entries)
    (childFrame : ∀ k, (∀ i∉privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B,
      k.lookup i=m.heap.lookup i) → rep k a)
    (separate : ∀ c∈outer, ∀ i∈[c.addr,c.base],i∉privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B)
    (view : ExtractorMove.View m.heap outer X owner) (size :
      m.size≤cap+(privateRows oldDir oldL oldR (SharedHandle.Alignment.locate entries) A B).toFinset.card)
    (hull : JoinVisibility.HullList d m.heap (a.store∪X) outer)
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store ∩ V
    ∃ (n : ExtractorMove.Mem) (b : TraversalState σ) (left out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      (replaceMerger Q).Runs m n (431*P.card+119*(newlyVisible a.store b.store).length+167+(spent b-spent a))
        (max m.size (cap+2*(3*P.card+(newlyVisible a.store b.store).length)+3)) ∧
      MoveRun step a (extractList a.store X) b ∧ Disjoint b.store V ∧
      V⊆vertexFinset (b.store∪V) ∧ 2*(vertexFinset (b.store∪V)).card≤(vertexFinset b.store).card+3*V.card ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) n).reg,n.heap⟩ (inputsAt false b.store V) dir l r left outer es ∧
      ∀ c∈out, FingerTree.Code.read n.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
        FingerTree.Code.read n.heap c.base 2=some (.ptr owner) := by
  simpa [replaceMerger] using replaceMergerFull_runs child.full d results m a cache childFrame separate view size hull old visible need cur own atNode

end DCH.JoinDelete.Physical.Reclaim
