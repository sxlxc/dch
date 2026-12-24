module
public import DCH.Unified.Merger.DisjointCoreWindow.ReadOwners
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {lo hi : Loc}
  {I : Inputs} {K : Finset Point} {u : Name} {s : Wide} {a : Anchors} {b : Bool}

def disconnectAndRead : Routine 35 10 := .seq 5 loadDamage (directLoop ports)

structure DamageRead (x : Data) (lo v hi : Loc) (t : Wide) : Prop where
  image : damageAddresses t = (damageOwners x lo v hi).image OwnerRec.addr
  exactSet : (owners x).toFinset.filter (fun o => o.addr ∈ damageAddresses t) =
    damageOwners x lo v hi
  headers : ∀ j, OwnerHeader x (t.reg (ownerPort j)) (t.reg (headerPort j))
  clear : ∀ o ∈ damageOwners x lo v hi, ∀ c i d k, x.jump c i d = some k →
    (x.lane c)[k]? ≠ some (o.dst d)

theorem damageStable {t : Wide} (st : Stable s t ports) :
    damageAddresses t = damageAddresses s := by
  have eq : ownerWords t ports = ownerWords s ports :=
    List.map_congr_left fun j _ => st.owner j
  ext i;rw [← port_mem,← port_mem,eq]

theorem disconnectAndRead_runs (live : LiveGraph x r h g tab) (l : Logical x I K u)
    (part : Split s.heap g f) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ t h' g' y, disconnectAndRead.Runs s t 96 s.size ∧ Split t.heap g' f ∧
      g'.keys = g.keys ∧ LiveGraph y r h' g' tab ∧ Logical y I K u ∧ y = {x with jump := y.jump} ∧
      PortsReady a (s.reg 1) (s.reg 9) t ∧ DamageRead y lo a.pivot hi t := by
  obtain ⟨v,one,hp,args,zero,valid,img,exactSet⟩ := loadDamage_runs live l part rd cur n
  have sp : Split v.heap g f := by rw [hp];exact part
  obtain ⟨t,h',g',y,two,split,dom,last,out,save,headers,step⟩ :=
    directLoop_runs live l sp zero (js:=ports) (by decide) valid
  have fixed (i : Fin 35) (a : i ≠ 3) (b : i ≠ 4) (c : i.val < 24 ∨ 30 ≤ i.val) :
      t.reg i = v.reg i := save i a b (by
    intro j _;simp only [ne_eq,headerPort,Fin.ext_iff];omega)
  have same := step.same
  refine ⟨t,h',g',y,(Routine.seq_runs 5 one two).mono le_rfl (max_le le_rfl one.output_size),
    split,dom,last,out,same,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact (fixed 0 (by decide) (by decide) (by decide)).trans args.left
  · exact (fixed 1 (by decide) (by decide) (by decide)).trans args.center
  · exact (fixed 2 (by decide) (by decide) (by decide)).trans args.right
  · exact (fixed 30 (by decide) (by decide) (by decide)).trans args.packetPtr
  · exact (fixed 31 (by decide) (by decide) (by decide)).trans args.rootPtr
  · rw [same,damageStable save];exact img
  · rw [same,damageStable save];exact exactSet
  · intro j;rw [same,save.owner];exact headers j (all_ports j)
  intro o m c i d k hit
  rw [same] at m ⊢
  have mem : o ∈ damageOwners x lo a.pivot hi := m
  have ptr := (port_mem (s:=v) (i:=o.addr)).mpr (by rw [img];exact Finset.mem_image_of_mem _ mem)
  exact (step.clear o (owners_mem mem) ptr _ _ _ _ hit).2

theorem DamageRead.no_incoming {j : ℕ} (out : DamageRead x lo a.pivot hi s)
    (l : Logical x I K u) (idx : (x.lane b)[j]? = some a.pivot) :
    ∀ i d, x.jump b i d ≠ some j := by
  intro i d hit
  obtain ⟨o,m,_,eq⟩ := incident_of_jump l hit idx
  exact out.clear o (Finset.mem_union_left _ m) b i d j hit (by rw [eq];exact idx)

theorem DamageRead.header_iff {q : ℕ} (g : Graph x r h) (out : DamageRead x lo a.pivot hi s) :
    (∃ j, s.reg (headerPort j) = .ptr q) ↔
    ∃ z ∈ x.both, ∃ o ∈ z.owner, o ∈ damageOwners x lo a.pivot hi ∧ q = z.addr := by
  constructor
  · rintro ⟨j,eq⟩
    rcases out.headers j with ⟨_,nil⟩|⟨z,m,o,n,ptr,hd⟩
    · simp [eq] at nil
    refine ⟨z,m,o,n,?_,Word.ptr.inj (eq.symm.trans hd)⟩
    rw [← out.exactSet]
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,m,n⟩),
      port_mem.mp (List.mem_map.mpr ⟨j,all_ports j,ptr⟩)⟩
  rintro ⟨z,m,o,n,dam,rfl⟩
  have hit : o.addr ∈ damageAddresses s := by rw [out.image];exact Finset.mem_image_of_mem _ dam
  obtain ⟨j,_,ptr⟩ := List.mem_map.mp (port_mem.mpr hit)
  rcases out.headers j with ⟨nil,_⟩|⟨w,mw,v,nv,eq,hd⟩
  · simp [ptr] at nil
  exact ⟨j,hd.trans (congrArg Word.ptr (by
    have same : v.addr = o.addr := Word.ptr.inj (eq.symm.trans ptr)
    have c := (owner_access g mw nv).2.1
    rw [same,(owner_access g m n).2.1] at c
    exact Word.ptr.inj (congrFun (Option.some.inj c.symm) 5)))⟩

end DCH.Unified.Merger.DisjointCoreWindow
