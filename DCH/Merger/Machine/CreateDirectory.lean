module

public import DCH.Merger.Machine.Fragment
public import DCH.Merger.Machine.RoutedSplice
public import DCH.Merger.Machine.HandleBuild
public import DCH.Merger.Machine.SourceHeader
import Mathlib.Tactic

/-! Allocate the left and right source headers, the directory which owns
them, and their return links. Setup preserves each convex source thread
and positions the two cursors for handle creation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

def saveRight := Fragment.straight [.copy 1 6]
def switchSide := Fragment.straight [.copy 9 7,.copy 6 0]

def header (d : Bool) : Fragment := ⟨_,SourceHeader.text_ d,SourceHeader.start d,SourceHeader.final_ d,by
  rw [SourceHeader.text_,SourceHeader.final_,Link.right_code]
  have stop := halt SourceHeader.finish_ (b:=1) (by simp [SourceHeader.finish_]) (by simp [SourceHeader.finish_]) (⟨fun _ => .nil,∅⟩ : Memory)
  change instruction SourceHeader.finish_ (entry SourceHeader.finish_ 1)=.halt at stop
  rw [stop]; rfl⟩

def dirOps : List Op :=
  [.copy 9 8,.allocate 9,.put ⟨9,3,7⟩,.put ⟨9,4,8⟩,.put ⟨7,2,9⟩,.put ⟨8,2,9⟩,.read 7 1 0,.read 8 1 1,.clear 2]

def dirRow (left right : ℕ) : Fin 9 → Word :=
  Function.update (Function.update (fun _ => .nil) 3 (.ptr left)) 4 (.ptr right)
def headers (l r : ℕ) (d : Bool) := if d then r else l

theorem lookup_of_fields {k : Storage} {i : ℕ} {row : Fin 9→Word}
    (fields : ∀ f, FingerTree.Code.read k i f=some (row f)) : k.lookup i=some row := by
  obtain ⟨r,lk,_⟩ := fetch (fields 0)
  have eq : r=row := funext (fun f => by simpa [FingerTree.Code.read,lk] using fields f)
  exact eq ▸ lk

private theorem attach (m : Memory) {left right : ℕ} (A B : List Cell)
    (lreg : m.regs 7=.ptr left) (rreg : m.regs 9=.ptr right) (sl : Thread m.heap left A) (sr : Thread m.heap right B) :
    ∃ n, (Fragment.straight dirOps).Runs m n 10 (m.heap.keys.card+1) ∧ Input n A B m.fresh ∧
      Directory n.heap m.fresh (headers left right) ∧ Thread n.heap left A ∧ Thread n.heap right B ∧
      n.heap.keys=insert m.fresh m.heap.keys ∧
      ∀ i r,m.heap.lookup i=some r → i≠left → i≠right → n.heap.lookup i=some r := by
  let h := m.heap.insert m.fresh (dirRow left right)
  let g := setField h left 2 (.ptr m.fresh)
  let k := setField g right 2 (.ptr m.fresh)
  have ex : Extends m.heap h := Extends.insert _ _ _ m.fresh_absent
  have head_ (q : ℕ) (xs : List Cell) (s : Thread m.heap q xs) : FingerTree.Code.read m.heap q 1=some (head xs) := by
    have e := s.forward.1
    cases xs <;> simpa [nextAt,head] using e
  have ll := head_ left A sl
  have rr := head_ right B sr
  have alive {a : ℕ} {v : Word} (eq : FingerTree.Code.read m.heap a 1=some v) : a∈m.heap.keys := by
    obtain ⟨_,lk,_⟩ := fetch eq; exact Finmap.mem_of_lookup_eq_some lk
  have aliveL : left∈h.keys := ex.keys (alive ll)
  have aliveR : right∈g.keys := by simpa [g,set_keys] using ex.keys (alive rr)
  let s : Memory := ⟨Function.update (Function.update m.regs 8 (.ptr right)) 9 (.ptr m.fresh),h⟩
  have start : runOps m [.copy 9 8,.allocate 9,.put ⟨9,3,7⟩,.put ⟨9,4,8⟩]=some s := by
    simp [runOps,Op.apply,change,dirRow,s,h,lreg,rreg,Function.update,Memory.fresh]
  let t : Memory := {s with heap:=g}
  let u : Memory := {t with heap:=k}
  have dptr : s.regs 9=.ptr m.fresh := by simp [s]
  have putL : (Op.put ⟨7,2,9⟩).apply s=some t := by
    simpa [t,g,dptr] using doWrite (field:=2) (src:=9) s (show s.regs 7=.ptr left by simpa [s,Function.update] using lreg) aliveL
  have e : t.regs 9=.ptr m.fresh := dptr
  have putR : (Op.put ⟨8,2,9⟩).apply t=some u := by
    simpa [u,k,e] using doWrite (field:=2) (src:=9) t (show t.regs 8=.ptr right by simp [t,s,Function.update]) aliveR
  have same (a : ℕ) (f : Fin 9) (safe : f≠2) : FingerTree.Code.read k a f=FingerTree.Code.read h a f :=
    (read_set_other _ _ _ _ _ _ (.inr safe)).trans (read_set_other _ _ _ _ _ _ (.inr safe))
  let v := u.set 0 (head A)
  let n := (v.set 1 (head B)).set 2 .nil
  have loadL : (Op.read 7 1 0).apply u=some v := doRead u (by simpa [u,t,s,Function.update] using lreg)
    ((same _ 1 (by decide)).trans (Extends.read ex ll))
  have loadR : (Op.read 8 1 1).apply v=some (v.set 1 (head B)) := doRead v (by simp [v,u,t,s,Memory.set,Function.update])
    ((same _ 1 (by decide)).trans (Extends.read ex rr))
  have full : runOps m dirOps=some n := by
    change runOps m ([.copy 9 8,.allocate 9,.put ⟨9,3,7⟩,.put ⟨9,4,8⟩]++
      [.put ⟨7,2,9⟩,.put ⟨8,2,9⟩,.read 7 1 0,.read 8 1 1,.clear 2])=_
    rw [run_append,start]
    simp [runOps,putL,putR,loadL,loadR,show (Op.clear 2).apply (v.set 1 (head B))=some n from rfl]
  have lift (a : ℕ) (xs : List Cell) (orig : Thread m.heap a xs) : Thread k a xs :=
    thread_set (thread_set (orig.extend ex) left _ 2 (by decide)) right _ 2 (by decide)
  refine ⟨n,by simpa [dirOps,Op.allocations] using Fragment.straight_run full,?_,?_,lift left A sl,lift right B sr,?_,?_⟩
  · constructor <;> simp [n,v,u,t,s,Memory.set,Function.update]
  · constructor
    · intro d
      exact (same _ _ (by cases d <;> decide)).trans (by cases d <;> simp [h,FingerTree.Code.read,dirRow,side,headers,Function.update])
    · intro d
      cases d with
      | true => simp [n,v,u,t,k,Memory.set,headers,set_read aliveR]
      | false =>
        change FingerTree.Code.read k left 2=some (.ptr m.fresh)
        by_cases eq : left=right
        · rw [eq]; simp [k,set_read aliveR]
        · change FingerTree.Code.read (setField g right 2 (.ptr m.fresh)) left 2=_
          rw [read_set_other _ _ _ _ _ _ (.inl eq)]; simp [g,set_read aliveL]
  · simp [n,v,u,t,k,g,h,Memory.set,set_keys,insertKeys]
  · intro i row lk nl nr
    apply lookup_of_fields
    intro f
    change FingerTree.Code.read (setField (setField h left 2 (.ptr m.fresh)) right 2 (.ptr m.fresh)) i f=_
    rw [read_set_other _ _ _ _ _ _ (.inl nr),read_set_other _ _ _ _ _ _ (.inl nl)]
    simp [FingerTree.Code.read,ex _ _ lk]

def setup := (((saveRight.seq (header false)).seq switchSide).seq (header true)).seq (Fragment.straight dirOps)

theorem setup_framed (m : Memory) (A B : List Cell) (l : m.regs 0=head A) (r : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup) :
    ∃ dir lh rh n, setup.Runs m n (7*(A.length+B.length)+41) (m.heap.keys.card+3) ∧
      Input n A B dir ∧ Directory n.heap dir (headers lh rh) ∧ Thread n.heap lh A ∧ Thread n.heap rh B ∧
      n.heap.keys.card=m.heap.keys.card+3 ∧ lh∉addresses A B ∧ rh∉addresses A B ∧ dir∉addresses A B ∧
      n.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∧
      (∀ i∈[dir,lh,rh], i∉m.heap.keys) ∧
      ∀ i row,m.heap.lookup i=some row → i∉addresses A B → n.heap.lookup i=some row := by
  let v := m.set 6 (head B)
  have entry_ : saveRight.Runs m v 2 m.heap.keys.card := by
    have go := Fragment.straight_run (ops:=[.copy 1 6]) (m:=m) (n:=v) (by simp [runOps,Op.apply,r,v,Memory.set])
    simpa [saveRight,Op.allocations] using go
  have vx : v.regs 0=head A := by simpa [v,Memory.set,Function.update] using l
  obtain ⟨lh,z,zrun,zsrc,zreg,_,_,zsz,⟨h,hf,hz,fresh⟩,save⟩ := SourceHeader.run false A v a vx
  have z6 : z.regs 6=head B := (save 6 (by decide) (by decide)).trans (by simp [v,Memory.set])
  let t := (z.set 7 (.ptr lh)).set 0 (head B)
  have next : switchSide.Runs z t 3 z.heap.keys.card := by
    have go := Fragment.straight_run (ops:=[.copy 9 7,.copy 6 0]) (m:=z) (n:=t) (by simp [runOps,Op.apply,zreg,z6,t,Memory.set,Function.update])
    simpa [switchSide,Op.allocations] using go
  have ex := Extends.insert h lh (SourceHeader.headerRow A) fresh
  have bz : Chain z.heap 1 B := hz ▸ ex.chain (hf.chain (by decide) b)
  have tr : t.regs 0=head B := by simp [t,Memory.set]
  obtain ⟨rh,u,urun,usrc,ureg,_,_,usz,⟨k,kf,hu,rfresh⟩,keep⟩ := SourceHeader.run true B t bz tr
  have old (addr : ℕ) (mem : addr∈addresses A B) : addr∈m.heap.keys := by
    rw [addresses,List.map_append] at mem; exact (List.mem_append.mp mem).elim (a.live _) (b.live _)
  have zk : z.heap.keys=insert lh m.heap.keys := by simp [hz,insertKeys,hf.keys,v,Memory.set]
  have uk : u.heap.keys=insert rh z.heap.keys := by simp [hu,insertKeys,kf.keys,t,Memory.set]
  have safeL : lh∉addresses A B := fun mem => fresh (hf.keys ▸ old _ mem)
  have safeR : rh∉addresses A B := fun mem => rfresh (kf.keys ▸ zk ▸ Finset.mem_insert_of_mem (old _ mem))
  have dis := (List.nodup_append.mp (by simpa [addresses] using nd : (A.map Cell.addr++B.map Cell.addr).Nodup)).2.2
  have fend (a : ℕ) (mem : a∈lh::(A.map Cell.addr).reverse) : a∉B.map Cell.addr := by
    rcases List.mem_cons.mp mem with rfl|ha
    · exact fun hb => safeL (by simpa [addresses] using List.mem_append_right (A.map Cell.addr) hb)
    · exact fun hb => dis a (List.mem_reverse.mp ha) a hb rfl
  have threadK : Thread k lh A := ⟨zsrc.forward.copy (fun i _ => kf.field i 1 (.inr (by decide))),
    zsrc.backward.copy (fun i hi => kf.field i 8 (.inl (fend i hi))),zsrc.unique,kf.chain (by decide) zsrc.cells⟩
  have lsrc : Thread u.heap lh A := hu ▸ threadK.extend (Extends.insert _ _ _ rfresh)
  have lr : u.regs 7=.ptr lh := (keep 7 (by decide) (by decide)).trans (by simp [t,Memory.set,Function.update])
  obtain ⟨n,final,inp,dir,ls,rs,keys,untouched⟩ := attach u A B lr ureg lsrc usrc
  have whole := Fragment.join (Fragment.join (Fragment.join (Fragment.join entry_ (show (header false).Runs v z _ _ from zrun)) next)
    (show (header true).Runs t u _ _ from urun)) final
  have sv : v.heap=m.heap := rfl
  have st : t.heap=z.heap := rfl
  have cap : n.heap.keys.card=u.heap.keys.card+1 := by rw [keys,Finset.card_insert_of_notMem u.fresh_absent]
  have safeD : u.fresh∉addresses A B := fun mem => u.fresh_absent (uk ▸ Finset.mem_insert_of_mem (zk ▸ Finset.mem_insert_of_mem (old _ mem)))
  refine ⟨u.fresh,lh,rh,n,whole.weaken (by omega) (by simp [sv,st] at *; omega),inp,dir,ls,rs,by rw [cap,usz,st,zsz,sv],safeL,safeR,safeD,by rw [keys,uk,zk],?_,?frame⟩
  case frame =>
    intro i row lk outside
    have member := Finmap.mem_of_lookup_eq_some lk
    have noL : i≠lh := fun eq => fresh (eq ▸ hf.keys ▸ member)
    have noR : i≠rh := fun eq => rfresh (eq ▸ kf.keys ▸ zk ▸ Finset.mem_insert_of_mem member)
    have ha : i∉A.map Cell.addr := fun hi => outside (by simpa [addresses] using List.mem_append_left (B.map Cell.addr) hi)
    have hb : i∉B.map Cell.addr := fun hi => outside (by simpa [addresses] using List.mem_append_right (A.map Cell.addr) hi)
    have lz : z.heap.lookup i=some row := by
      rw [hz,Finmap.lookup_insert_of_ne _ noL]
      apply lookup_of_fields
      intro f
      rw [hf.field i f (.inl ha)]
      simp [v,Memory.set,FingerTree.Code.read,lk]
    have lu : u.heap.lookup i=some row := by
      rw [hu,Finmap.lookup_insert_of_ne _ noR]
      apply lookup_of_fields
      intro f
      rw [kf.field i f (.inl hb)]
      simp [t,Memory.set,FingerTree.Code.read,lz]
    exact untouched _ _ lu noL noR
  intro i hi hm
  rcases List.mem_cons.mp hi with rfl|hi
  · exact u.fresh_absent (uk ▸ Finset.mem_insert_of_mem (zk ▸ Finset.mem_insert_of_mem hm))
  rcases List.mem_cons.mp hi with rfl|hi
  · exact fresh (hf.keys ▸ hm)
  obtain rfl : i=rh := by simpa using hi
  exact rfresh (kf.keys ▸ zk ▸ Finset.mem_insert_of_mem hm)

theorem setup_run (m : Memory) (A B : List Cell) (l : m.regs 0=head A) (r : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup) :
    ∃ dir lh rh n, setup.Runs m n (7*(A.length+B.length)+41) (m.heap.keys.card+3) ∧
      Input n A B dir ∧ Directory n.heap dir (headers lh rh) ∧ Thread n.heap lh A ∧ Thread n.heap rh B ∧
      n.heap.keys.card=m.heap.keys.card+3 ∧ lh∉addresses A B ∧ rh∉addresses A B ∧ dir∉addresses A B ∧
      n.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∧
      ∀ i∈[dir,lh,rh], i∉m.heap.keys := by
  obtain ⟨dir,l,r,n,go,input,dd,sl,sr,size,hl,hr,hd,keys,fresh,_⟩ := setup_framed m A B l r a b nd
  exact ⟨dir,l,r,n,go,input,dd,sl,sr,size,hl,hr,hd,keys,fresh⟩

end DCH.Merger.Physical.SharedHandle.Creation
